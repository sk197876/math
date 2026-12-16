(** OpenAI (2026), Lemma 2.2, blueprint lt:curvedvariation.
    The second fundamental form vanishes on the flat reference surface. *)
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

From Federer Require Import NormBoundedLinearTopology NormDifferentialLinear
  NormMetric HomSpaceTopology InnerNormedTopology.
From OpenAI2026aer Require Import TensorTrace.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatTube.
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
Hypothesis flat : forall y, S y -> forall u v, Xi y u v = 0.

(** Source for [aer_flat_tube]: blueprint lt:new-lift,
    after eq:lt:lift:mixed. Take zero for the curvature bound. *)
Lemma aer_flat_tube : @aer_nearest_tube R n m S U 0.
Proof.
constructor.
- exact surface.
- exact: lexx.
- move=> y sy b form; apply: ge_ereal_sup=> _ [->|[v [w [tv [tw [_ [_ ->]]]]]]] //.
  have val := @flat y sy v w.
  rewrite (@tensor y sy b form) (height_projector_fixed surface sy tv)
    (height_projector_fixed surface sy tw) in val.
  by rewrite val inner_norm0.
- exact: aer_tube_open tube.
- exact: aer_tube_unique tube.
- exact: aer_tube_range tube.
by move=> q _; rewrite mulr0 mul0r ler01.
Qed.

(** Source for [aer_flat_tensor_derivative]: blueprint lt:new-lift,
    after eq:lt:lift:mixed. Compare with the zero extension. *)
Lemma aer_flat_tensor_derivative :
  @aer_tensor_derivative_bound R n S 0 Xi.
Proof.
move=> W G y L sy agree dg v tv a w.
have zero x (sx : S x) (_ : W x) : Xi x = 0.
  apply: hom_ext=> u; apply: hom_ext=> t; rewrite !hom_zeroE; exact: flat.
have dc := @norm_differential_constant R E J N OJ GN GJ W y 0 (norm_differential_interior dg).
have eqn := @aer_relative_derivatives_agree R n S J OJ GJ Xi W W G (fun _ => 0) y
  L 0 sy agree zero dg dc v tv.
by rewrite eqn !hom_zeroE inner_norm0 expr0n /= !mul0r.
Qed.

(** Source for [aer_flat_mean_derivative]: blueprint
    lt:curvedvariation, item:lt:cv:flat. *)
Lemma aer_flat_mean_derivative (D : E -> H) :
  @aer_tangential_derivative R n m S (aer_mean_field Xi) D ->
  forall y, S y -> D y = 0.
Proof.
move=> dh y sy.
have zero x (sx : S x) (_ : setT x) : aer_mean_field Xi x = 0.
  rewrite /aer_mean_field /aer_tensor_trace; apply: big1=> i _; exact: flat.
have dc := @norm_differential_constant R E E N N GN GN setT y 0
  ((norm_domain_interior_neighbourhood GN setT y).2 (open_nbhs_nbhs (conj openT I))).
rewrite (dh setT (fun _ => 0) y 0 sy zero dc).
by apply: hom_ext=> v; rewrite hom_compE !hom_zeroE.
Qed.
Local Notation lift := (@aer_lift R n S Xi f).
Variable D : E -> H.
Hypotheses (mn : (m <= n)%N) (high : @is_euclidean_submanifold R n m 3 S)
  (dh : @aer_tangential_derivative R n m S (aer_mean_field Xi) D)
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

(** Source for [aer_flat_lift_identity]: blueprint lt:new-lift,
    flat case of eq:lt:lift:main. *)
Theorem aer_flat_lift_identity :
  IP F (tau y) - IP tilt G0 = IP Y (set_val T).
Proof.
have est := @aer_lift_pointwise R n m S U 0 aer_flat_tube Xi f tensor D
  mn high dh aer_flat_tensor_derivative tang q F Y uq df dy T.
have dz := aer_flat_mean_derivative dh sy.
have bound (a b c d t u v w i j : R) :
    `|a - b + c + d| <= 4*0*t*u*v +
      (2 * i*0^+3*t^+2+6*j*0^+2*w*t)*N X0 ->
    d = 0 -> b - c = a.
  have rhs : 4*0*t*u*v+(2 * i*0^+3*t^+2+6*j*0^+2*w*t)*N X0 = 0 by ring.
  move=> hi d0; rewrite d0 addr0 rhs normr_le0 in hi.
  move/eqP: hi=> hi; rewrite -[a]subr0 -hi; ring.
apply: (bound _ _ _ _ _ _ _ _ _ _ est).
by rewrite dz hom_zeroE (bil0r hb).
Qed.
End FlatTube.
