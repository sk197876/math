(** Federer (1969), 4.1.30, pp. 387–388:
    the actual partial derivative-image coefficient
    is single-valued. Uniqueness of the approximate
    differential on its tangent and the independent
    exterior graph laws prove existence without
    choosing exceptional differential values. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading PartialFunctionUP MeasureApproximateDifferentialUniqueness
  PartialExteriorMapUP PartialExteriorMapSealed PartialExteriorMapModel
  CurrentRectifiableDifferentialImageUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [current_rectifiable_differential_image_exists]: the
    coefficient of the first integral display
    of 4.1.30, pp. 387–388, as an
    actual partial graph, with no noncritical
    assumption in this unnormalised operator. *)
Theorem current_rectifiable_differential_image_exists (R:realType) n nu m
    (W:set (R_n R n)) (G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m):
  exists a:partial_function (R_n R n) (exterior_power (R_n R nu) m),
    @is_current_rectifiable_differential_image R n nu m W G xi a.
Proof.
pose relation:=@current_rectifiable_differential_image_relation R n nu m W G xi.
have hSingle:forall x v w,relation x v->relation x w->v=w.
  move=>x v w hV hW.
  case:hV=>[[hOutside hV]|[d [hLinear [hInside [hD hV]]]]].
  - case:hW=>[[hOutside' hW]|[e [hLinear' [hInside' _]]]].
    + exact:eq_trans hV (esym hW).
    + exfalso;exact:hOutside hInside'.
  - case:hW=>[[hOutside hW]|[e [hLinear' [hInside' [hE hW]]]]].
    + exfalso;exact:hOutside hInside.
    + have hSame:d=e:=measure_approximate_differential_unique hD hE;subst e.
      have hMaps:=@partial_exterior_map_proof_independent R (R_n R n) (R_n R nu)
        m d hLinear hLinear'.
      rewrite -hMaps in hW.
      exact:partial_function_single_valued hV hW.
pose a:=@Build_partial_function (R_n R n) (exterior_power (R_n R nu) m)
  relation hSingle.
exists a=>x v;reflexivity.
Qed.
