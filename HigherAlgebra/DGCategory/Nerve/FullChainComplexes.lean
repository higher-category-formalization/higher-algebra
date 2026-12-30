module

public import HigherAlgebra.DGCategory.Nerve.ChainComplexes
public import HigherAlgebra.DGCategory.Nerve.Induced

/-!
# Families of chain complexes with a given property

Let `Q` be a property of the chain complexes in a preadditive category. The complexes with this
property form a full differential graded subcategory of the category of all chain complexes. We
write out coherence and the action of monotone maps for its families in each degree.
-/

@[expose] public section

open CategoryTheory Finset

universe v u

namespace HigherAlgebra

open MappingComplex DGCategory DGNerve

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- The differential graded category of the chain complexes with the property `Q`. -/
noncomputable abbrev fullChainComplexDGCategory (Q : ObjectProperty (ChainComplex A ℤ)) :
    DGCategory.{max u v, v} ℤ Q.FullSubcategory :=
  (chainComplexDGCategory A).induced fun K => K.obj

/-- A chain complex with a property is determined by the chain complex. -/
theorem fullSubcategory_obj_injective (Q : ObjectProperty (ChainComplex A ℤ)) :
    Function.Injective fun K : Q.FullSubcategory => K.obj :=
  fun _ _ h => ObjectProperty.FullSubcategory.ext h

variable {Q : ObjectProperty (ChainComplex A ℤ)} {n : ℕ}

/-- Coherence of a family of chain complexes with the property `Q`, in each degree. -/
theorem isCoherent_fullChainComplexDGCategory_iff
    (x : (fullChainComplexDGCategory Q).Family n) :
    (fullChainComplexDGCategory Q).IsCoherent x ↔
      ∀ (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) (h : HasEnds I a b m) (k : ℤ),
        differential (sub_add_cancel m 1) (x.2 I h : Family (x.1 a).obj (x.1 b).obj m) k =
          ∑ i : {i // i ∈ I ∧ a < i ∧ i < b}, (-1 : ℤ) ^ #{j ∈ I | i.1 < j} •
            ((x.2 (I.erase i) (by grind : HasEnds _ a b (m - 1)) :
                Family (x.1 a).obj (x.1 b).obj (m - 1)) k -
              compose (h.degree_add (i := i.1) (by grind))
                (x.2 {j ∈ I | i.1 ≤ j} (by grind : HasEnds _ i b _))
                (x.2 {j ∈ I | j ≤ i.1} (by grind : HasEnds _ a i _)) k) :=
  isCoherent_chainComplexDGCategory_iff (ofInduced x)

open Classical in
/-- The action of a monotone map on a family of chain complexes with the property `Q`, in each
degree. -/
theorem pullback_fullChainComplexDGCategory {m : ℕ} (α : Fin (m + 1) →o Fin (n + 1))
    (x : (fullChainComplexDGCategory Q).Family n) :
    (fullChainComplexDGCategory Q).pullback α x =
      ⟨fun j => x.1 (α j), fun J {a b} {q} h =>
        if hα : Set.InjOn α J then x.2 (J.image α) (h.image α hα)
        else if hJ : #J = 2 ∧ α a = α b then
          (fun k => eqToHom (by simp only [hJ.2, show q = 0 by grind, add_zero]) :
            Family (x.1 (α a)).obj (x.1 (α b)).obj q)
        else 0⟩ :=
  ofInduced_injective (fullSubcategory_obj_injective Q)
    (pullback_chainComplexDGCategory α (ofInduced x))

end HigherAlgebra
