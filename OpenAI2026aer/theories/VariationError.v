(** OpenAI (2026), Lemma 2.2, blueprint lt:curvedvariation.
    Estimate the term containing the normal derivative of mean curvature. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormDifferentialLocal NormDifferentialDirectional
  NormDifferentialFiniteCalculus GrassmannAbbreviations EuclideanInnerProduct
  HilbertFormCompactness InnerProductUP InnerProductLaws InnerNorm HomInner
  EuclideanHomOperator FiniteCoordinates TangentConeUP NormalConeUP
  EuclideanSubmanifoldUP InnerMetric.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.
From OpenAI2026aer Require Import NearestTube NearestDifferential TangentTensor
  OperatorCalculus TangentRegularity ShapeTrace LiftField LiftNormal
  TensorDerivative MeanField RelativeDerivative LiftCurvature TiltBlock
  ShapeInverse LiftBlocks LiftEstimate LiftPointwise.

From Federer Require Import HomSpaceTopology InnerNormedTopology InnerNormInequalities.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section VariationError.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation GO := (@euclidean_operator_norm_is_norm R n n).
Local Notation OJ := (@mk2_height_second_operator_norm R n).
Local Notation GJ := (@mk2_height_second_operator_norm_is_norm R n).
Local Notation swap := (@mk2_height_swap_linear R n).
Local Notation iota := (@coordinate_basis R n).
Local Notation basis := (@coordinate_basisP R n).
Local Notation X := (inner_metric_space hB).
Variable S : set X.
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Tan y := (norm_tangent_cone N S y).
Local Notation Nor y := (inner_normal_cone N B S y).
Variable U : set X.
Variable k : R.
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation hb := (inner_bilinear hB).
Hypothesis tube : @aer_nearest_tube R n m S U k.
Variables (Xi : E -> J) (f : E -> E).
Hypothesis tensor : @aer_reference_tensor R n m S Xi.
Local Notation surface := (aer_tube_manifold tube).
Local Notation lift := (@aer_lift R n S Xi f).
Variable D : E -> H.
Hypotheses (mn : (m <= n)%N) (high : @is_euclidean_submanifold R n m 3 S)
  (dh : @aer_tangential_derivative R n m S (aer_mean_field Xi) D)
  (curv : @aer_tensor_derivative_bound R n S k Xi)
  (tang : forall x, S x -> Tan x (f x)).
Variables (q : E) (F Y : H).
Local Notation y := (p q).
Local Notation z := (q-p q).
Local Notation X0 := (f y).
Hypotheses (uq : U q) (df : has_norm_differential N N setT f y F)
  (dy : has_norm_differential N N U lift q Y).
Local Notation sy := (aer_tube_range tube uq).
Local Notation plane := (@aer_tangent_plane R n m S y surface sy).
Local Notation IP := (hom_inner hB hB basis).
Local Notation G0 := (aer_tangent_block plane F).
Variable T : projection_grassmann R n m.
Local Notation e := (aer_tilt plane T).
Local Notation tilt := (aer_tilt_operator plane T).


Local Notation dn := (@aer_normal_derivative R n m S D).
Local Notation eta := (ON (dn y)).

(** Source for [aer_mean_error]: blueprint lt:curvedvariation,
    eq:lt:cv:h. The displacement is normal at the nearest point. *)
Lemma aer_mean_error :
  `|B z (D y X0)| <= eta*N z*N X0.
Proof.
have nz := @mk2_height_normal_in_projector_kernel R n m S y z surface sy
  (aer_tube_normal tube uq).
have sym := orthogonal_projector_symmetric (projection_grassmannP plane).
have vanish : B z (tau y (D y X0)) = 0.
  by rewrite -(@aer_tangent_planeE R n m S y surface sy) -sym aer_tangent_planeE nz
    (bil0l hb).
have eqn : B z (dn y X0) = B z (D y X0).
  by rewrite /aer_normal_derivative (linB (hom_eval_linear X0)) hom_compE
    (bilBr hb) vanish subr0.
rewrite -eqn; apply: (le_trans (inner_cauchy hB _ _)).
rewrite [eta * _]mulrC -mulrA.
exact: (ler_wpM2l (inner_norm_nonnegative hB z) (hom_operator_norm_bound hB hB basis _ _)).
Qed.

(** Source for [aer_lift_error]: blueprint lt:curvedvariation,
    item:lt:cv:main, before integration. *)
Theorem aer_lift_error :
  `|IP F (tau y) - IP tilt G0 - IP Y (set_val T)| <=
    4*k*N z*e*ON G0 +
    (eta*N z+2 * m%:R*k^+3*(N z)^+2+6*Num.sqrt (m%:R : R)*k^+2*Num.sqrt e*N z)*N X0.
Proof.
have lift_bound := @aer_lift_pointwise R n m S U k tube Xi f tensor D mn high dh curv
  tang q F Y uq df dy T.
have combine (a b c d t u v w i : R) :
    `|a - b + c + d| <= t + (u+v)*w ->
    `|d| <= i*w -> `|b - c - a| <= t+(i+u+v)*w.
  move=> high1 high2.
  have eqn : b-c-a = d - (a-b+c+d) by ring.
  rewrite eqn; apply: (le_trans (ler_normB _ _)).
  apply: (le_trans (lerD high2 high1)); rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
exact: (combine _ _ _ _ _ _ _ _ _ lift_bound aer_mean_error).
Qed.
End VariationError.
