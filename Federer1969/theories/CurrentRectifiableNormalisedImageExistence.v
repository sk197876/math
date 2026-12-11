(** Federer (1969), 4.1.30, p. 388:
    prove the original normalized approximate summand
    exists as a partial function. Actual approximate
    differential uniqueness and the intrinsic exterior norm
    give single-valuedness. No approximate differential is
    chosen at an exceptional point. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness ExteriorGrading
  PartialFunctionUP MeasureUP MeasureRestriction HausdorffMeasure
  MeasureApproximateDifferentialUniqueness PartialExteriorNormLaws
  PartialExteriorMapUP PartialExteriorMapSealed PartialExteriorMapModel
  CurrentRectifiableNormalisedImageUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_normalised_image_exists]: the
    intrinsic coefficient in the displayed full-fibre
    sum of 4.1.30, p. 388. Its graph
    exists before the opaque map is selected. *)
Theorem current_rectifiable_normalised_image_exists (R:realType) n nu m
    (W:set (R_n R n)) (G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m):
  exists u:partial_function (R_n R n) (exterior_power (R_n R nu) m),
    @is_current_rectifiable_normalised_image R n nu m W G xi u.
Proof.
pose relation:=@current_rectifiable_normalised_image_relation R n nu m W G xi.
have hSingle:forall x a b,relation x a->relation x b->a=b.
  move=>x a b ha hb.
  case:ha=>[[hOff ->]|[d [hLinear [j [z [hW [hD [hJ [hPositive [hValue hA]]]]]]]]]].
  - case:hb=>[[hOff' ->]|[e [hLinear' [k [w [hW' _]]]]]];first reflexivity.
    exfalso;exact:hOff hW'.
  - case:hb=>[[hOff ->]|[e [hLinear' [k [w [hW' [hE [hK [hPositive' [hValue' hB]]]]]]]]]].
    + exfalso;exact:hOff hW.
    + have hSame:d=e:=measure_approximate_differential_unique hD hE.
      subst e.
      have hJK:j=k:=partial_exterior_norm_unique hJ hK.
      subst k.
      have hMaps:=@partial_exterior_map_proof_independent R (R_n R n) (R_n R nu)
        m d hLinear hLinear'.
      rewrite -hMaps in hValue'.
      have hZW:z=w:=partial_function_single_valued hValue hValue'.
      by rewrite hA hB hZW.
pose u:=@Build_partial_function (R_n R n) (exterior_power (R_n R nu) m)
  relation hSingle.
exists u=>x v;reflexivity.
Qed.
