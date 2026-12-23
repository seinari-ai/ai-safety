import Grounding.Recurrent
import Mathlib.CategoryTheory.Sites.Sheaf

/-! Bundled objects of the category of sheaves on the causal site. -/

open CategoryTheory
namespace Grounding

variable {I O G : Type}

def Rule.asSheaf (R : Rule I O G) : Sheaf (J (I := I) (O := O)) (Type) :=
  ⟨R.sections, (isSheaf_iff_isSheaf_of_type J _).mpr R.isSheaf⟩

def Latent.calibrationSheaf {X : WorldModelSite I O} [Group G] (P : Latent X G) :
    Sheaf (J (I := I) (O := O)) (Type) :=
  ⟨P.gauges ⋙ forget GrpCat, (isSheaf_iff_isSheaf_of_type J _).mpr P.gauges_isSheaf⟩

end Grounding
