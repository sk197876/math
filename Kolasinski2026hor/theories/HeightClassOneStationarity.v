(** MK2, Corollary 4.8. Stationarity on smooth compact tests
    implies vanishing of the first variation on the compactly
    supported class-one test formed with the displacement. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm HilbertFormCompactness RealNormUP NormMetric HomSpaceTopology EuclideanHomOperator FiniteCoordinates
  NormRegularity NormClassOneUP NormDifferentialUP NormDifferentialLocal NormDifferentialDirectional NormDifferentialLinear
  NormBoundedLinearTopology SmoothCompactSet MeasureUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariation.
From MK2 Require Import HeightClassOneTestApproximation HeightStationaryIntegralLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightClassOneStationarity.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation E := (real_norm_metric_space NX).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation I := (@has_simplified_first_variation_value R n m).

Definition mk2_height_extend_differential (G : set X) (D : X -> H) x : H :=
  if `[<G x>] then D x else 0.

Lemma mk2_height_differential_off_compact (G : set X) (C : smooth_compact_set NX G)
    (f : X -> X) (D : X -> H) :
  open (G : set E) -> is_norm_class_one_field N N G f D ->
  (forall x, ~ smooth_compact_carrier C x -> f x=0) ->
  forall x, ~ smooth_compact_carrier C x -> mk2_height_extend_differential G D x = 0.
Proof.
move=> hOpen hClass hOff x hx.
rewrite /mk2_height_extend_differential; case: asboolP=> hG //.
pose W := G `\` smooth_compact_carrier C.
have hClosed := compact_closed (@metric_hausdorff R E) (smooth_compact_is_compact C).
have hW : open (W : set E) := openI hOpen (closed_openC hClosed).
have hxW : W x := conj hG hx.
have hI := (norm_domain_interior_neighbourhood NX W x).2 (open_nbhs_nbhs (conj hW hxW)).
have hD := norm_differential_restrict (fun y (hy : W y)=>hy.1) hI
  (norm_class_one_differential hClass hG).
have hConst := @norm_differential_constant R X X N N NX NX W x 0 hI.
have h0 : has_norm_differential N N W f x 0.
  apply: (norm_differential_domain_agreement NX _ hConst).
  by move=> y hy; rewrite (hOff y hy.2).
exact: (@norm_differential_unique R X X N N NX NX W f x (D x) 0 hD h0).
Qed.

Lemma mk2_height_class_one_stationarity (V : set GB -> \bar R) (G : set X)
    (g : X -> X) (D : X -> H) (K : smooth_compact_set NX G) :
  is_measure V -> open (G : set E) ->
  (forall C : smooth_compact_set NX G, measure_measurable V (pi @^-1` smooth_compact_carrier C) /\
    V (pi @^-1` smooth_compact_carrier C) \is a fin_num) ->
  (forall f Df, @is_first_variation_test_field R n G f Df ->
    I V (mk2_height_extend_differential G Df) 0%E) ->
  is_norm_class_one_field N N G g D ->
  (forall x, ~ smooth_compact_carrier K x -> g x=0) ->
  I V (mk2_height_extend_differential G D) 0%E.
Proof.
move=> hV hOpen hFinite hStat hD hOff.
have [C [f [Df [hKC [hTest [hFC hLim]]]]]] :=
  @mk2_height_class_one_test_approximation R n G g D K hOpen hD hOff.
have [hMeas hFin] := hFinite C.
apply: (@mk2_height_stationary_integral_limit R n m V (smooth_compact_carrier C)
  (mk2_height_extend_differential G D) (fun i=>mk2_height_extend_differential G (Df i))
  (fine (V (pi @^-1` smooth_compact_carrier C))) hV hMeas (esym (fineK hFin))).
- by move=> i; exact: hStat (f i) (Df i) (hTest i).
- move=> x hx; split.
  + exact: (mk2_height_differential_off_compact hOpen hD hOff (fun hK=>hx (hKC x hK))).
  + move=> i; exact: (mk2_height_differential_off_compact hOpen
      (first_variation_test_differential (hTest i)) (hFC i) hx).
- move=> e he.
  have [j hj] := hLim e he.
  exists j=> i hi x hx.
  have hG := smooth_compact_in_domain C x hx.
  by rewrite /mk2_height_extend_differential (asboolT hG); exact: hj i hi x hx.
Qed.
End HeightClassOneStationarity.
