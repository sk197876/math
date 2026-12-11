(** Giusti (2003), Theorem 10.5, p. 354. A smooth vector test and
    its full differential give precisely the value and gradient
    representatives in the quadratic test space. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanCoordinateMetric FiniteCoordinates FieldCoordinateFunctional NormRegularityLinearMaps
  InnerMetric InnerNorm InnerNormedTopology Hom RealNormUP HilbertFormCompactness NormDifferentialUP
  Distributions SmoothTestEvaluation ModuleQuotient SubspaceCarrier CurrentMapDifferential
  EllipticSystemForms EllipticTestExtension MeasureUP MeasureRestriction.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient SquareIntegrableFields
  BoundaryScalarTestRealization DirichletVectorTestAssembly DirichletVolumeFunctional DirichletTestGradientEmbedding.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryVectorTestCoordinates.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation mu := (measure_restrict Leb (U : set E)).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) (U : set E)).
Local Notation F := (GRing.Lmodule.clone R (E -> R^o) _).
Local Notation S := (@giusti_ltwo_subspace R E mu hm).
Local Notation V := (subspace_space S).
Local Notation valF := (@subspace_val R F S).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tV := (@giusti_10_61_test_values R m k U hU).
Local Notation tG := (@giusti_10_15_dirichlet_test_gradient_representative R m k U hU).
Local Notation e := (@coordinate_basis R m).
Local Notation D f := (@current_map_differential R m k setT f).

Lemma giusti_10_5_assembled_test_coordinates (phi : {ffun 'I_k -> DT}) :
  let f := @giusti_10_61_assemble_vector_test R m k U hU phi in
  (forall j x, valF (tV phi j) x=f x j) /\
  (forall i j x, valF (tG phi (i,j)) x=D f x (e i) j).
Proof.
move=> f; split.
- by move=> j x; rewrite giusti_10_61_test_valuesE /f /giusti_10_61_assemble_vector_test ffunE.
move=> i j x; rewrite giusti_10_15_dirichlet_test_gradient_representativeE.
case: (pselect (U x))=> hx; first by rewrite /f giusti_10_61_assembled_gradient_entry.
have hf := @giusti_10_61_assemble_vector_test_compact R m k U hU phi.
have hOut := (@elliptic_test_restricted_gradient R m k U f hf).2 x hx.
by rewrite hOut hom_zeroE ffunE /distribution_test_value smooth_test_value_outside.
Qed.

Theorem giusti_10_5_vector_test_coordinates (f : X -> Y) :
  is_elliptic_system_test U f ->
  exists phi : {ffun 'I_k -> DT},
    (forall j x, valF (tV phi j) x=f x j) /\
    (forall i j x, valF (tG phi (i,j)) x=D f x (e i) j).
Proof.
move=> hTest.
have [hSmooth [K [hK [hKU hOff]]]] := hTest.
have hCoord j : exists theta : DT, tv theta = fun x => f x j.
  apply: (@giusti_10_3_scalar_test_representation R m U hU (fun x => f x j) K _ hK hKU _).
  - move=> q.
    pose L := @field_coordinate_functional R k j.
    have hL : norm_bounded_linear NY NS L.
      exists 1; split; first exact: ler01.
      by move=> y; rewrite /L /field_coordinate_functional /= mul1r; exact: euclidean_coordinate_norm_bound.
    have h := @norm_class_postcompose_linear R X Y R^o NX NY NS GX GY GS U f L q hL (hSmooth q).
    have eL : (fun x => L (f x)) = fun x => f x j by [].
    by rewrite eL in h.
  by move=> x hx; rewrite hOff // ffunE.
have [theta hTheta] := choice hCoord.
pose phi : {ffun 'I_k -> DT} := [ffun j => theta j].
have hVal j x : valF (tV phi j) x=f x j.
  by rewrite giusti_10_61_test_valuesE /phi ffunE hTheta.
have eAssembly : @giusti_10_61_assemble_vector_test R m k U hU phi = f.
  by apply: funext=> x; apply/ffunP=> j; rewrite /giusti_10_61_assemble_vector_test ffunE -hVal giusti_10_61_test_valuesE.
exists phi.
by move: (@giusti_10_5_assembled_test_coordinates phi); rewrite eAssembly.
Qed.
End BoundaryVectorTestCoordinates.
