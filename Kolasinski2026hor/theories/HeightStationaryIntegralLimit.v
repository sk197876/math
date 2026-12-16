(** MK2, Corollary 4.8. The first-variation integral passes
    to the uniform limit of compactly supported smooth tests. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal ereal lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerProductLaws InnerNorm FiniteCoordinates EuclideanHomOperator HomSpaceTopology
  HomInner MetricSubsetBackground MeasureUP MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic
  FiniteMeasureUniformIntegralZero.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardOrthogonalProjectors
  AllardProjectionGapDecomposition AllardVarifolds AllardFirstVariation.
From MK2 Require Import HeightTraceNormBound HeightFiniteSupportIntegralLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightStationaryIntegralLimit.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation bP := (@coordinate_basisP R n).
Local Notation N := (inner_norm hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation IP := (hom_inner hP hP bP).
Local Notation GB := (grassmann_bundle R n m).
Local Notation I := (@simplified_first_variation_integrand R n m).
Local Notation pi := (@grassmann_bundle_point R n m).

Lemma mk2_height_stationary_integral_limit (V : set GB -> \bar R)
    (C : set X) (D : X -> H) (D' : nat -> X -> H) (c : R) :
  is_measure V -> measure_measurable V (pi @^-1` C) -> V (pi @^-1` C)=c%:E ->
  (forall i, has_simplified_first_variation_value V (D' i) 0%E) ->
  (forall x, ~ C x -> D x=0 /\ forall i, D' i x=0) ->
  (forall e, 0<e -> exists j, forall i, (j<=i)%N -> forall x, C x -> ON (D' i x-D x)<e) ->
  has_simplified_first_variation_value V D 0%E.
Proof.
move=> hV hC hc hI hOff hUnif.
apply: (@mk2_height_uniform_supported_integral_zero R GB V hV (pi @^-1` C) c
  (fun i=>I (D' i)) (I D) hC hc hI).
- move=> z hz; have [hD hD'] := hOff z.1 hz.
  split.
  + by rewrite /simplified_first_variation_integrand hD
      (bil0l (inner_bilinear (hom_inner_productP hP hP bP))).
  + by move=> i; rewrite /simplified_first_variation_integrand (hD' i)
      (bil0l (inner_bilinear (hom_inner_productP hP hP bP))).
move=> e he.
have hn0 : (0 : R)<=n%:R := ler0n R n.
have hOne : (0 : R)<1 := ltr01.
have hn : 0 < (n%:R+1 : R) by lra.
have hEn : 0<e/(n%:R+1) by rewrite divr_gt0.
have [j hj] := hUnif (e/(n%:R+1)) hEn.
exists j=> i hi z hz.
pose S := (set_val z.2 : H).
have hS : is_orthogonal_projector hP bP m S := projection_grassmannP z.2.
have hPS := orthogonal_projector_symmetric hS.
have hPI := orthogonal_projector_idempotent hS.
have hON : ON S<=1.
  apply: (@hom_operator_norm_least R X X (@euclidean_inner_product R n) (@euclidean_inner_product R n)
    hP hP n (@coordinate_basis R n) bP S 1 ler01)=> x.
  rewrite mul1r; exact: (@allard_projector_nonexpansion R n S hPI hPS x).1.
change (is_true (`|IP (D' i z.1) S-IP (D z.1) S|<e)).
rewrite -(bilBl (inner_bilinear (hom_inner_productP hP hP bP))).
apply: le_lt_trans (mk2_height_trace_operator_bound (D' i z.1-D z.1) S) _.
have hA := hj i hi z.1 hz.
have hE : (e/(n%:R+1))*(n%:R+1)=e by rewrite divfK // gt_eqF.
have hN0 : 0<=ON (D' i z.1-D z.1) := hom_operator_norm_nonnegative hP hP bP _.
have hB := ler_wpM2l (mulr_ge0 (ler0n R n) hN0) hON; rewrite mulr1 in hB.
apply: le_lt_trans hB _.
nra.
Qed.
End HeightStationaryIntegralLimit.
