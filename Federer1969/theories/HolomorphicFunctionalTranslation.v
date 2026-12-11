(** Federer (1969), 4.2.29, p. 435. Translate each functional
    stratum from the origin to the chosen support point,
    retaining its actual independent complex differential family. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed
  FiniteCoordinates RealNormUP NormMetric NormDifferentialUP
  NormClosureLaws NormBoundedLinearTopology HolomorphicCoordinateNorm
  ComplexNormUP ComplexModulus HolomorphicLinear HolomorphicUP
  HolomorphicSourceTranslation FunctionalHolomorphicSubmanifoldUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [functional_holomorphic_source_translation]:
    the translated original functional strata at a support
    point in Federer 4.2.29, p. 435, with the exact original
    complex equations and differential family. *)
Theorem functional_holomorphic_source_translation (R : realType) n m
    (U S : set (coordinate_space (ComplexScalars.C R) n)) a :
  @is_functional_holomorphic_submanifold R n m U S ->
  @is_functional_holomorphic_submanifold R n m
    [set x | U (a+x)] [set x | S (a+x)].
Proof.
move=> [hMN [hU [f [g [hF [hG [hEquation hDiff]]]]]]].
pose X := coordinate_space (ComplexScalars.C R) n.
pose XR := restricted_space (ComplexScalars.embed R) X.
pose CR := restricted_space (ComplexScalars.embed R) (ComplexScalars.C R)^o.
pose NX := @holomorphic_coordinate_norm R n.
pose hNX := complex_norm_real (@holomorphic_coordinate_norm_laws R n).
pose XT := real_norm_metric_space hNX.
pose A : set X := [set x | U (a+x)].
have hA : @open XT A := @open_comp XT XT (fun x => a + x) U
  (fun x _ => @real_norm_metric_translate_continuous R XR NX hNX a x) hU.
split; first exact hMN.
split; first exact hA.
exists (fun i x => f i (a+x)), (fun x => g (a+x)); split.
- move=> i; exact: holomorphic_source_translation (hF i).
split; first exact: holomorphic_source_translation hG.
split; first by move=> x; exact: hEquation (a+x).
move=> x hx.
have [D [hD hIndependent]] := hDiff (a+x) hx.
exists D; split; last exact hIndependent.
move=> i.
have [hI hB hRest] := hD i.
constructor.
- have [r [hr hBall]] := hI.
  exists r; split=> // y hy.
  change (U (a+(x+y))); rewrite addrA.
  exact: hBall y hy.
- exact hB.
move=> e he.
have [d [hd hSmall]] := hRest e he.
exists d; split=> // y hy hdY.
have hDir : U ((a+x)+y) by rewrite -addrA; exact hy.
have hBound := hSmall y hDir hdY.
change (@complex_modulus R (f i (a+(x+y)) - f i (a+x) -
  complex_hom_real (D i) y) <= e * NX y).
by rewrite addrA.
Qed.
