(** Federer (1969), 4.1.30, p. 388:
    the scalar coarea auxiliary agrees with the
    original normalized vector pairing wherever that
    vector is defined. Scalar zero at a
    critical Jacobian belongs only to the auxiliary,
    and does not totalize the vector coefficient. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness ExteriorGrading AlternatingForms
  AlternatingPairing PairingLinear ExtendedRealOrderTopology
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction
  MeasureUP MeasureRestriction HausdorffMeasure MeasureApproximateDifferentialUP
  PartialExteriorNormUP PartialExteriorMapUP PartialExteriorMapSealed
  CurrentRectifiableNormalisedImageUP CurrentRectifiableNormalisedImageSealed
  CurrentRectifiablePairingQuotientUP CurrentRectifiablePairingQuotientSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section RectifiablePairingQuotientLaws.
Variable R:realType.
Variables n nu m:nat.
Local Notation X:=(R_n R n).
Local Notation Y:=(R_n R nu).
Variable W:set X.
Variable G:X->Y.
Variable xi:X->exterior_power X m.
Variable k:Y->A_m Y R^o m.
Local Notation q:=(@CurrentRectifiablePairingQuotient.value R n nu m W G xi k).

(** Source for [current_rectifiable_pairing_quotient_outside]: the
    proof's scalar auxiliary is zero off original
    W in 4.1.30, p. 388. *)
Lemma current_rectifiable_pairing_quotient_outside x:
  ~W x->partial_function_graph q x 0%E.
Proof.
move=>hX;apply:(@CurrentRectifiablePairingQuotient.laws R n nu m W G xi k x 0%E).2.
left;by split.
Qed.

(** Source for [current_rectifiable_pairing_quotient_normalised_value]:
    pairing the actual normalized summand in 4.1.30,
    p. 388, gives the actual scalar
    coarea auxiliary on its original domain. *)
Theorem current_rectifiable_pairing_quotient_normalised_value x v:
  partial_function_graph (@CurrentRectifiableNormalisedImage.value R n nu m W G xi) x v->
  partial_function_graph q x (pairing v (k (G x)))%:E.
Proof.
move=>hValue;apply:(@CurrentRectifiablePairingQuotient.laws R n nu m W G xi k x _).2.
have[[hOutside hZero]|[d [hLinear [j [z [hWX [hApprox [hNorm [_ [hZ hFormula]]]]]]]]]]:=
  (@CurrentRectifiableNormalisedImage.laws R n nu m W G xi x v).1 hValue.
- left;split;first exact:hOutside.
  by rewrite hZero -pairing_leftE linear0.
- right;exists d,hLinear,j,z;split;first exact:hWX.
  split;first exact:hApprox.
  split;first exact:hNorm.
  split;first exact:hZ.
  by rewrite hFormula (Bilinear.bilZl (@pairing_bilinear R Y R^o m)).
Qed.

(** Source for [current_rectifiable_pairing_quotient_critical]: scalar
    zero on a genuine critical point is
    an auxiliary in the coarea proof of
    4.1.30, p. 388, without asserting
    a normalized vector value there. *)
Theorem current_rectifiable_pairing_quotient_critical x
    (d:partial_function X Y) (hLinear:has_partial_linear_representative d)
    (z:exterior_power Y m):
  W x->
  is_measure_approximate_differential (inner_norm (@euclidean_inner_productP R nu))
    (inner_norm_real_norm (@euclidean_inner_productP R n))
    (measure_restrict (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m) W) m
    (partial_function_source_restrict W (partial_function_total G)) x d->
  is_partial_exterior_norm m d 0->
  partial_function_graph (@PartialExteriorMaps.value R X Y m d hLinear) (xi x) z->
  partial_function_graph q x 0%E.
Proof.
move=>hWX hApprox hNorm hValue.
apply:(@CurrentRectifiablePairingQuotient.laws R n nu m W G xi k x 0%E).2.
right;exists d,hLinear,0%R,z;split;first exact:hWX.
split;first exact:hApprox.
split;first exact:hNorm.
split;first exact:hValue.
by rewrite invr0 mul0r.
Qed.
End RectifiablePairingQuotientLaws.
