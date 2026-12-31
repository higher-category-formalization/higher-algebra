module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.InitialFinalObjects
public import LeanFormalizations.Quasicategories.FinalObjects
public import LeanFormalizations.Quasicategories.LeftRightFibrations
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences

/-!
# Final objects in fibers of inner fibrations and pairings

Let `q : M ⟶ B` be an inner fibration of simplicial sets. For each vertex `b` of `B`, the strict
fiber `pullback q (SSet.const b)` is a quasicategory (`quasicategory_pullback_const`).

An object `m` of `M` is final in its fiber (`IsFiberFinal q m`) if its lift to the fiber over
`q m` is homotopy final (`SimplicialMap.IsHFinal`). Because the fiber is a quasicategory, this is
equivalent to the relative boundary-lifting condition in `M` over `q m`
(`isFiberFinal_iff_exists_boundary_extension`). The full subcategory on these objects
(`fiberFinalSubcomplex q`) consists of the simplices whose vertices are fiber-final
(`mem_fiberFinalSubcomplex_iff`), and is a quasicategory whenever `M` is
(`quasicategory_fiberFinalSubcomplex`). Finally, `q` has a fiber-final object over every vertex of
`B` (`IsFiberRepresentable q`) if and only if each fiber has a final object in the sense of
`IsFinal` (`isFiberRepresentable_iff_forall_exists_isFinal`).

For a pairing of quasicategories `p : M ⟶ C ⨯ D` (a right fibration with `C` and `D`
quasicategories), both projections `p ≫ prod.fst` and `p ≫ prod.snd` are inner fibrations, so all
these properties apply to both components (`pairing_universalObjects_properties`).
-/

open CategoryTheory Limits Opposite HigherToposTheory
open LeanFormalizations.Quasicategories
  (IsFinal boundaryLastVertex rightFibrations rightFibrations_le_innerFibrations)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

section Definitions

@[expose] public section

/-- A vertex `m` of `M` is final in its fiber over `q` if the corresponding vertex of the strict
fiber `pullback q (SSet.const (q m))` is homotopy final. -/
abbrev IsFiberFinal {M B : SSet.{u}} (q : M ⟶ B) (m : M _⦋0⦌) : Prop :=
  ∃ z : (pullback q (SSet.const (q.app (op ⦋0⦌) m) : (Δ[0] : SSet.{u}) ⟶ B)) _⦋0⦌,
    (pullback.fst q (SSet.const (q.app (op ⦋0⦌) m) : (Δ[0] : SSet.{u}) ⟶ B)).app (op ⦋0⦌) z = m ∧
      SimplicialMap.IsHFinal z

/-- The full subcomplex of `M` spanned by the vertices that are final in their `q`-fiber. -/
abbrev fiberFinalSubcomplex {M B : SSet.{u}} (q : M ⟶ B) : M.Subcomplex :=
  fullSubcategory M fun X ↦ ∃ m, SSet.HomotopyCategory.mk m = X ∧ IsFiberFinal q m

/-- A map `q : M ⟶ B` is representable by fiber-final objects if every vertex of `B` admits a
fiber-final vertex of `M` lying over it. -/
abbrev IsFiberRepresentable {M B : SSet.{u}} (q : M ⟶ B) : Prop :=
  ∀ b : B _⦋0⦌, ∃ m : M _⦋0⦌, q.app (op ⦋0⦌) m = b ∧ IsFiberFinal q m

end

end Definitions

public section

private theorem isPullback_prod_terminal (C D : SSet.{u}) :
    IsPullback (prod.fst : C ⨯ D ⟶ C) (prod.snd : C ⨯ D ⟶ D)
      (terminal.from C) (terminal.from D) :=
  ⟨⟨Subsingleton.elim _ _⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ prod.lift s.fst s.snd)
    (fun _ ↦ prod.lift_fst _ _)
    (fun _ ↦ prod.lift_snd _ _)
    (fun _ _ h₁ h₂ ↦ prod.hom_ext (by simpa using h₁) (by simpa using h₂))⟩⟩

/-- The first projection from a binary product with a quasicategory is an inner fibration. -/
theorem innerFibrations_prod_fst (C D : SSet.{u}) [D.Quasicategory] :
    SSet.innerFibrations (prod.fst : C ⨯ D ⟶ C) :=
  SSet.innerFibrations.of_isPullback (isPullback_prod_terminal C D).flip
    ((SSet.quasicategory_iff_innerFibration D).1 inferInstance).mem

/-- The second projection from a binary product with a quasicategory is an inner fibration. -/
theorem innerFibrations_prod_snd (C D : SSet.{u}) [C.Quasicategory] :
    SSet.innerFibrations (prod.snd : C ⨯ D ⟶ D) :=
  SSet.innerFibrations.of_isPullback (isPullback_prod_terminal C D)
    ((SSet.quasicategory_iff_innerFibration C).1 inferInstance).mem

/-- The strict fiber of an inner fibration over any vertex is a quasicategory. -/
theorem quasicategory_pullback_const {M B : SSet.{u}} (q : M ⟶ B) [SSet.InnerFibration q]
    (b : B _⦋0⦌) : (pullback q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)).Quasicategory := by
  rw [SSet.quasicategory_iff_of_isTerminal (pullback.snd q (SSet.const b))
    SSet.stdSimplex.isTerminalObj₀]
  exact ⟨SSet.innerFibrations.of_isPullback (IsPullback.of_hasPullback q (SSet.const b))
    (SSet.mem_innerFibrations q)⟩

private theorem mono_pullback_fst_const {M B : SSet.{u}} (q : M ⟶ B) (b : B _⦋0⦌) :
    Mono (pullback.fst q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) :=
  ⟨fun _ _ h ↦ pullback.hom_ext h (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

private theorem pullback_fst_const_app_zero_injective {M B : SSet.{u}} (q : M ⟶ B) (b : B _⦋0⦌) :
    Function.Injective
      ((pullback.fst q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)).app (op ⦋0⦌)) := by
  have := mono_pullback_fst_const q b
  intro z₁ z₂ h
  have hc : (SSet.const z₁ : (Δ[0] : SSet.{u}) ⟶ _) ≫ pullback.fst q (SSet.const b) =
      (SSet.const z₂ : (Δ[0] : SSet.{u}) ⟶ _) ≫ pullback.fst q (SSet.const b) := by
    rw [SSet.const_comp, SSet.const_comp, h]
  have hconst := (cancel_mono (pullback.fst q (SSet.const b))).1 hc
  simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hconst

private theorem fiber_app_fst_comp {M B : SSet.{u}} (q : M ⟶ B) (b : B _⦋0⦌)
    (z : (pullback q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) _⦋0⦌) :
    q.app (op ⦋0⦌) ((pullback.fst q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)).app (op ⦋0⦌) z) =
      b := by
  simpa [SSet.const_app] using ConcreteCategory.congr_hom
    (NatTrans.congr_app (pullback.condition (f := q)
      (g := (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))) (op ⦋0⦌)) z

private theorem exists_pullback_const_vertex {M B : SSet.{u}} (q : M ⟶ B) (m : M _⦋0⦌) :
    ∃ z : (pullback q (SSet.const (q.app (op ⦋0⦌) m) : (Δ[0] : SSet.{u}) ⟶ B)) _⦋0⦌,
      (pullback.fst q (SSet.const (q.app (op ⦋0⦌) m) : (Δ[0] : SSet.{u}) ⟶ B)).app (op ⦋0⦌) z =
        m := by
  let l : (Δ[0] : SSet.{u}) ⟶ pullback q (SSet.const (q.app (op ⦋0⦌) m) : (Δ[0] : SSet.{u}) ⟶ B) :=
    pullback.lift (SSet.const m) (𝟙 (Δ[0] : SSet.{u})) (by rw [SSet.const_comp, Category.id_comp])
  have hl : l ≫ pullback.fst q (SSet.const (q.app (op ⦋0⦌) m) : (Δ[0] : SSet.{u}) ⟶ B) =
      SSet.const m :=
    pullback.lift_fst _ _ _
  refine ⟨l.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0), ?_⟩
  simpa [SSet.const_app] using ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌))
    (SSet.stdSimplex.obj₀Equiv.symm 0)

/-- A vertex `m` is final in its fiber of an inner fibration `q` if and only if every boundary of a
positive-dimensional simplex in the fiber through `m` with last vertex `m` can be filled in that
fiber. -/
theorem isFiberFinal_iff_exists_boundary_extension {M B : SSet.{u}} (q : M ⟶ B)
    [SSet.InnerFibration q] (m : M _⦋0⦌) :
    IsFiberFinal q m ↔
      ∀ (n : ℕ) (f : (∂Δ[n + 1] : SSet.{u}) ⟶ M),
        f.app (op ⦋0⦌) (boundaryLastVertex n) = m → f ≫ q = SSet.const (q.app (op ⦋0⦌) m) →
          ∃ g : Δ[n + 1] ⟶ M, ∂Δ[n + 1].ι ≫ g = f ∧ g ≫ q = SSet.const (q.app (op ⦋0⦌) m) := by
  let b := q.app (op ⦋0⦌) m
  let π := pullback.fst q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)
  have := quasicategory_pullback_const q b
  have := mono_pullback_fst_const q b
  constructor
  · rintro ⟨z, hz, hfin⟩ n f hfv hfq
    have hfin' : IsFinal (pullback q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) z :=
      (SimplicialMap.isHFinal_iff_isFinal z).1 hfin
    let f' : (∂Δ[n + 1] : SSet.{u}) ⟶ pullback q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) :=
      pullback.lift f (SSet.stdSimplex.isTerminalObj₀.from _) (by rw [hfq, SSet.comp_const])
    have hf'π : f' ≫ π = f := pullback.lift_fst _ _ _
    have hf'v : f'.app (op ⦋0⦌) (boundaryLastVertex n) = z := by
      apply pullback_fst_const_app_zero_injective q b
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hf'π (op ⦋0⦌)) (boundaryLastVertex n)
      exact h.trans (hfv.trans hz.symm)
    obtain ⟨g', hg'⟩ := hfin' n f' hf'v
    refine ⟨g' ≫ π, ?_, ?_⟩
    · rw [← Category.assoc, hg', hf'π]
    · rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
  · intro hlift
    obtain ⟨z, hz⟩ := exists_pullback_const_vertex q m
    refine ⟨z, hz, (SimplicialMap.isHFinal_iff_isFinal z).2 ?_⟩
    intro n f' hf'v
    have hfv : (f' ≫ π).app (op ⦋0⦌) (boundaryLastVertex n) = m := by
      change π.app (op ⦋0⦌) (f'.app (op ⦋0⦌) (boundaryLastVertex n)) = m
      rw [hf'v, hz]
    have hfq : (f' ≫ π) ≫ q = SSet.const b := by
      rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
    obtain ⟨g, hgb, hgq⟩ := hlift n (f' ≫ π) hfv hfq
    let g' : (Δ[n + 1] : SSet.{u}) ⟶ pullback q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) :=
      pullback.lift g (SSet.stdSimplex.isTerminalObj₀.from _) (by rw [hgq, SSet.comp_const])
    refine ⟨g', (cancel_mono π).1 ?_⟩
    rw [Category.assoc, pullback.lift_fst, hgb]

private theorem homotopyCategory_mk_injective {M : SSet.{u}} :
    Function.Injective (SSet.HomotopyCategory.mk (X := M)) :=
  SSet.HomotopyCategory.objEquiv.symm.injective

/-- A simplex belongs to the full subcategory of fiber-final objects if and only if all of its
vertices are fiber-final. -/
theorem mem_fiberFinalSubcomplex_iff {M B : SSet.{u}} (q : M ⟶ B) (n : ℕ) (s : M _⦋n⦌) :
    s ∈ (fiberFinalSubcomplex q).obj (op ⦋n⦌) ↔
      ∀ i : Fin (n + 1), IsFiberFinal q (M.map (⦋0⦌.const ⦋n⦌ i).op s) := by
  rw [mem_fullSubcategory_obj]
  constructor
  · intro h i
    obtain ⟨m, hm, hfin⟩ := h (⦋0⦌.const ⦋n⦌ i)
    rwa [← homotopyCategory_mk_injective hm]
  · intro h v
    have hv : v = ⦋0⦌.const ⦋n⦌ (v.toOrderHom 0) := by
      apply SimplexCategory.Hom.ext
      ext x
      fin_cases x
      rfl
    rw [hv]
    exact ⟨_, rfl, h (v.toOrderHom 0)⟩

/-- If `M` is a quasicategory, the full subcategory spanned by the fiber-final objects of `q` is a
quasicategory. -/
theorem quasicategory_fiberFinalSubcomplex {M B : SSet.{u}} (q : M ⟶ B) [M.Quasicategory] :
    (fiberFinalSubcomplex q : SSet.{u}).Quasicategory :=
  fullSubcategory_quasicategory _

/-- An inner fibration `q : M ⟶ B` is representable by fiber-final objects if and only if every
strict fiber of `q` admits a final object in the sense of `IsFinal`. -/
theorem isFiberRepresentable_iff_forall_exists_isFinal {M B : SSet.{u}} (q : M ⟶ B)
    [SSet.InnerFibration q] :
    IsFiberRepresentable q ↔
      ∀ b : B _⦋0⦌, ∃ z : (pullback q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) _⦋0⦌,
        IsFinal (pullback q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) z := by
  constructor
  · intro h b
    obtain ⟨m, rfl, z, -, hz⟩ := h b
    have := quasicategory_pullback_const q (q.app (op ⦋0⦌) m)
    exact ⟨z, (SimplicialMap.isHFinal_iff_isFinal z).1 hz⟩
  · intro h b
    obtain ⟨z, hz⟩ := h b
    refine ⟨(pullback.fst q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)).app (op ⦋0⦌) z,
      fiber_app_fst_comp q b z, ?_⟩
    have := quasicategory_pullback_const q b
    have hfin : SimplicialMap.IsHFinal z := (SimplicialMap.isHFinal_iff_isFinal z).2 hz
    have haux : ∀ (b' : B _⦋0⦌), b' = b →
        ∃ w : (pullback q (SSet.const b' : (Δ[0] : SSet.{u}) ⟶ B)) _⦋0⦌,
          (pullback.fst q (SSet.const b' : (Δ[0] : SSet.{u}) ⟶ B)).app (op ⦋0⦌) w =
            (pullback.fst q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)).app (op ⦋0⦌) z ∧
            SimplicialMap.IsHFinal w := by
      rintro _ rfl
      exact ⟨z, rfl, hfin⟩
    exact haux _ (fiber_app_fst_comp q b z)

/-- For an inner fibration `q : M ⟶ B` whose source is a quasicategory, all four fiber-finality
and representability properties hold. -/
theorem innerFibration_fiberFinal_properties {M B : SSet.{u}} (q : M ⟶ B)
    [SSet.InnerFibration q] [M.Quasicategory] :
    (∀ b : B _⦋0⦌, (pullback q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)).Quasicategory) ∧
    (∀ m : M _⦋0⦌, IsFiberFinal q m ↔
      ∀ (n : ℕ) (f : (∂Δ[n + 1] : SSet.{u}) ⟶ M),
        f.app (op ⦋0⦌) (boundaryLastVertex n) = m → f ≫ q = SSet.const (q.app (op ⦋0⦌) m) →
          ∃ g : Δ[n + 1] ⟶ M, ∂Δ[n + 1].ι ≫ g = f ∧ g ≫ q = SSet.const (q.app (op ⦋0⦌) m)) ∧
    ((∀ (n : ℕ) (s : M _⦋n⦌), s ∈ (fiberFinalSubcomplex q).obj (op ⦋n⦌) ↔
        ∀ i : Fin (n + 1), IsFiberFinal q (M.map (⦋0⦌.const ⦋n⦌ i).op s)) ∧
      (fiberFinalSubcomplex q : SSet.{u}).Quasicategory) ∧
    (IsFiberRepresentable q ↔
      ∀ b : B _⦋0⦌, ∃ z : (pullback q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) _⦋0⦌,
        IsFinal (pullback q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) z) :=
  ⟨quasicategory_pullback_const q,
    isFiberFinal_iff_exists_boundary_extension q,
    ⟨mem_fiberFinalSubcomplex_iff q, quasicategory_fiberFinalSubcomplex q⟩,
    isFiberRepresentable_iff_forall_exists_isFinal q⟩

/-- For a pairing of quasicategories `p : M ⟶ C ⨯ D` (a right fibration with `C` and `D`
quasicategories), both component projections `p ≫ prod.fst` and `p ≫ prod.snd` satisfy the
fiber-quasicategory, boundary-extension, full-subcategory, and representability properties of
universal objects. -/
theorem pairing_universalObjects_properties :
    ∀ (C D M : SSet.{u}) [C.Quasicategory] [D.Quasicategory] (p : M ⟶ C ⨯ D), rightFibrations p →
      ((∀ b : C _⦋0⦌,
          (pullback (p ≫ prod.fst) (SSet.const b : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory) ∧
        (∀ m : M _⦋0⦌, IsFiberFinal (p ≫ prod.fst) m ↔
          ∀ (n : ℕ) (f : (∂Δ[n + 1] : SSet.{u}) ⟶ M),
            f.app (op ⦋0⦌) (boundaryLastVertex n) = m →
            f ≫ (p ≫ prod.fst) = SSet.const ((p ≫ prod.fst).app (op ⦋0⦌) m) →
              ∃ g : Δ[n + 1] ⟶ M, ∂Δ[n + 1].ι ≫ g = f ∧
                g ≫ (p ≫ prod.fst) = SSet.const ((p ≫ prod.fst).app (op ⦋0⦌) m)) ∧
        ((∀ (n : ℕ) (s : M _⦋n⦌), s ∈ (fiberFinalSubcomplex (p ≫ prod.fst)).obj (op ⦋n⦌) ↔
            ∀ i : Fin (n + 1), IsFiberFinal (p ≫ prod.fst) (M.map (⦋0⦌.const ⦋n⦌ i).op s)) ∧
          (fiberFinalSubcomplex (p ≫ prod.fst) : SSet.{u}).Quasicategory) ∧
        (IsFiberRepresentable (p ≫ prod.fst) ↔
          ∀ b : C _⦋0⦌,
            ∃ z : (pullback (p ≫ prod.fst) (SSet.const b : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌,
              IsFinal (pullback (p ≫ prod.fst) (SSet.const b : (Δ[0] : SSet.{u}) ⟶ C)) z)) ∧
      ((∀ b : D _⦋0⦌,
          (pullback (p ≫ prod.snd) (SSet.const b : (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory) ∧
        (∀ m : M _⦋0⦌, IsFiberFinal (p ≫ prod.snd) m ↔
          ∀ (n : ℕ) (f : (∂Δ[n + 1] : SSet.{u}) ⟶ M),
            f.app (op ⦋0⦌) (boundaryLastVertex n) = m →
            f ≫ (p ≫ prod.snd) = SSet.const ((p ≫ prod.snd).app (op ⦋0⦌) m) →
              ∃ g : Δ[n + 1] ⟶ M, ∂Δ[n + 1].ι ≫ g = f ∧
                g ≫ (p ≫ prod.snd) = SSet.const ((p ≫ prod.snd).app (op ⦋0⦌) m)) ∧
        ((∀ (n : ℕ) (s : M _⦋n⦌), s ∈ (fiberFinalSubcomplex (p ≫ prod.snd)).obj (op ⦋n⦌) ↔
            ∀ i : Fin (n + 1), IsFiberFinal (p ≫ prod.snd) (M.map (⦋0⦌.const ⦋n⦌ i).op s)) ∧
          (fiberFinalSubcomplex (p ≫ prod.snd) : SSet.{u}).Quasicategory) ∧
        (IsFiberRepresentable (p ≫ prod.snd) ↔
          ∀ b : D _⦋0⦌,
            ∃ z : (pullback (p ≫ prod.snd) (SSet.const b : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌,
              IsFinal (pullback (p ≫ prod.snd) (SSet.const b : (Δ[0] : SSet.{u}) ⟶ D)) z)) := by
  intro C D M _ _ p hp
  have hpInner : SSet.innerFibrations p := rightFibrations_le_innerFibrations p hp
  have : SSet.InnerFibration (p ≫ prod.fst) :=
    ⟨SSet.innerFibrations.comp_mem _ _ hpInner (innerFibrations_prod_fst C D)⟩
  have : SSet.InnerFibration (p ≫ prod.snd) :=
    ⟨SSet.innerFibrations.comp_mem _ _ hpInner (innerFibrations_prod_snd C D)⟩
  have : M.Quasicategory := SSet.quasicategory_of_innerFibration (p ≫ prod.fst)
  exact ⟨innerFibration_fiberFinal_properties (p ≫ prod.fst),
    innerFibration_fiberFinal_properties (p ≫ prod.snd)⟩

end

end HigherAlgebra.Quasicategory
