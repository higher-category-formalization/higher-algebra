module

public import HASpec.Ch02.S04.S01.I006
import HigherAlgebra.Operad.Cartesian.WeakCartesianRestriction

public section

open CategoryTheory HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherToposTheory (PreservesFiniteProductDiagrams)
open HigherToposTheory.FiniteLimitColimit (functorSubcategory restrictFunctors_ι)

universe u

namespace HABook

/-- Higher Algebra, Proposition 2.4.1.6. Restriction to the fiber over `⟨1⟩` is an equivalence from
weak Cartesian structures to functors that preserve finite products. -/
theorem weakCartesianRestriction : HASpec.weakCartesianRestriction.{u} := by
  intro X D _ _ p h _
  have h' : IsCartesianMonoidal p := fun e T K₀ H₀ K H hK₀ hH₀ hK hH ↦
    h.2 e T K₀ H₀ K H
      ⟨fun i ↦ i.down.elim0, hK₀.isCocartesianFamily.1, hK₀.isCocartesianFamily.2⟩ hH₀
      ⟨fun i ↦ ⟨⟨(hK.isCocartesianFamily_ρ i).1, (hK.isCocartesianFamily_ρ i).2⟩, hK.ι₀_comp i,
        hK.ι₁_comp i⟩, hK.isCocartesianFamily.1, hK.isCocartesianFamily.2⟩ hH
  have key : ∀ P : (X ⟶ D) → Prop, IsWeakCartesianStructure p = P →
      ∃ r : (functorSubcategory X D P : SSet.{u}) ⟶ (functorSubcategory
          (nerveFiber p (.obj 1)) D PreservesFiniteProductDiagrams : SSet.{u}),
        r ≫ (functorSubcategory _ D _).ι =
            (functorSubcategory X D P).ι ≫ (MonoidalClosed.pre (nerveFiberι p (.obj 1))).app D ∧
          SSet.categoricalEquivalences r := by
    rintro _ rfl
    exact ⟨_, restrictFunctors_ι _ _,
      categoricalEquivalences_restrictFunctors_nerveFiberι h' h.1.1 h.1.2 D⟩
  exact key _ (funext fun _ ↦ propext (and_congr_left' isOperadMonoid_iff_isProductCone))

end HABook
