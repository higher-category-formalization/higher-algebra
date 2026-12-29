module

public import HigherAlgebra.DGCategory.Elements
public import Mathlib.CategoryTheory.Limits.HasLimits
import HigherAlgebra.DGCategory.Presentation

/-!
# Colimits of differential graded categories

The category of small differential graded categories over a small ring has all small colimits. The
colimit of a diagram is presented by the arrows of its members, with the equations that make the
maps to the colimit differential graded functors that are compatible with the diagram.
-/

public section

open CategoryTheory Limits

universe u

namespace HigherAlgebra.DGCat

variable {k : Type u} [CommRing k] {J : Type u} [SmallCategory J] (F : J ⥤ DGCat.{u, u} k)

private inductive Gen : (Σ j, (F.obj j).carrier) → (Σ j, (F.obj j).carrier) → ℤ → Type u
  | mk {j : J} {X Y : (F.obj j).carrier} {n : ℤ} (f : ((F.obj j).str.Map X Y).X n) :
      Gen ⟨j, X⟩ ⟨j, Y⟩ n

private def coconeLabelling (E : DGCat.{u, u} k) (s : F.cocones.obj E) :
    Labelling (Gen F) E where
  obj a := DGFunctor.obj (s.app a.1) a.2
  hom | .mk f => DGFunctor.mapHom (s.app _) f

private theorem isCorepresentable_cocones : F.cocones.IsCorepresentable := by
  refine isCorepresentable_of_labelling F.cocones (coconeLabelling F) (fun E s t h => ?_)
    (fun G t => Labelling.ext_of_arrow (fun _ => rfl) fun | .mk f => rfl) fun E φ h => ?_
  · refine NatTrans.ext (funext fun j => ?_)
    refine DGFunctor.ext_of_heq (fun X => congrArg (fun φ => φ.obj ⟨j, X⟩) h) fun f => ?_
    exact (Arrow.mk.inj (congrArg (fun φ => φ.arrow (.mk f)) h)).2.2
  · have hom {X Y : E.carrier} {n : ℤ} {f g : (E.str.Map X Y).X n}
        (h' : ∀ (E' : DGCat.{u, u} k) (G : E ⟶ E') (t : F.cocones.obj E'),
          coconeLabelling F E' t = φ.map G → DGFunctor.mapHom G f = DGFunctor.mapHom G g) :
        f = g :=
      Arrow.mk_injective (h _ _ _ fun E' G t ht => congrArg (Arrow.mk _ _) (h' E' G t ht))
    let c (j : J) : F.obj j ⟶ E := DGFunctor.ofMapHom (fun X => φ.obj ⟨j, X⟩)
      (fun f => φ.hom (.mk f))
      (fun f g => hom fun E' G t ht => (ht.rec (motive := fun ψ _ =>
        ψ.hom (.mk (f + g)) = ψ.hom (.mk f) + ψ.hom (.mk g))
        (DGFunctor.mapHom_add (t.app j) f g)).trans (DGFunctor.mapHom_add G _ _).symm)
      (fun a f => hom fun E' G t ht => (ht.rec (motive := fun ψ _ =>
        ψ.hom (.mk (a • f)) = a • ψ.hom (.mk f))
        (DGFunctor.mapHom_smul (t.app j) a f)).trans (DGFunctor.mapHom_smul G _ _).symm)
      (fun n m f => hom fun E' G t ht => (ht.rec (motive := fun ψ _ =>
        ψ.hom (.mk (((F.obj j).str.Map _ _).d n m f)) = (E'.str.Map _ _).d n m (ψ.hom (.mk f)))
        (DGFunctor.mapHom_d (t.app j) m f)).trans (DGFunctor.mapHom_d G _ _).symm)
      (fun X => hom fun E' G t ht => (ht.rec (motive := fun ψ _ =>
        ψ.hom (.mk ((F.obj j).str.one X)) = E'.str.one (ψ.obj ⟨j, X⟩))
        (DGFunctor.mapHom_one (t.app j) X)).trans (DGFunctor.mapHom_one G _).symm)
      (fun h g f => hom fun E' G t ht => (ht.rec (motive := fun ψ _ =>
        ψ.hom (.mk ((F.obj j).str.comp h g f)) = E'.str.comp h (ψ.hom (.mk g)) (ψ.hom (.mk f)))
        (DGFunctor.mapHom_comp (t.app j) h g f)).trans (DGFunctor.mapHom_comp G _ _ _).symm)
    refine ⟨{ app := c, naturality := fun i j a => ?_ },
      Labelling.ext_of_arrow (fun _ => rfl) fun | .mk f => rfl⟩
    refine hom_ext fun n f => h _ _ _ fun E' G t ht => ?_
    have hw : F.map a ≫ t.app j = t.app i := (t.naturality a).trans (Category.comp_id _)
    exact ht.rec (motive := fun ψ _ => ψ.arrow (.mk (DGFunctor.mapHom (F.map a) f.hom)) =
      ψ.arrow (.mk f.hom)) (congrArg (fun G => Arrow.map G f) hw)

/-- The category of small differential graded categories has all small colimits. -/
instance : HasColimitsOfSize.{u, u} (DGCat.{u, u} k) where
  has_colimits_of_shape _ _ :=
    { has_colimit F :=
        have := isCorepresentable_cocones F
        ⟨⟨_, IsColimit.ofCorepresentableBy F.cocones.corepresentableBy⟩⟩ }

end HigherAlgebra.DGCat
