(** MK2, Definition 7.2. The area integrand is the square root of the
    sum of the squared Hilbert norms of the exterior powers. The
    Hilbert product is the one used in Federer 1.7.9 and 3.2.33. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLinearMaps EuclideanExteriorGramRank.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [mk2_7_2_area_integrand]: MK2, Definition 7.2.
    The ordinal indexes degrees zero through m, including the empty
    exterior power. *)
Definition mk2_7_2_area_integrand (R : realType) m n
    (L : Hom (R_n R m) (R_n R n)) : R :=
  Num.sqrt (\sum_(i : 'I_m.+1) euclidean_exterior_gram (val i) L).
