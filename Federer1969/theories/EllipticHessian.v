(** Federer (1969), 5.2.5, p. 539. In the integration by
    parts for directional derivatives of a harmonic map,
    the differential of Df in direction v equals D(D_v f).
    The actual second differential of 3.1.11, p. 219,
    supplies both sides on the original open set. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness EuclideanHomInnerCharts EuclideanHomOperator
  EuclideanHomCompositionBound RealNormUP NormDifferentialUP NormOperatorNormUP ContinuousOperatorUP
  ContinuousMultilinearOne ContinuousMultilinearNorm ContinuousMultilinearSealed
  NormRegularity NormClassHigherUP NormClassHigherFields NormRegularityLinearMaps
  NormRegularityDerivativeField NormRegularityOperations NormDifferentialLocal
  NormDifferentialFiniteCalculus NormHigherDifferentialFirst NormHigherDifferentialFields
  NormSecondDifferential SmoothDirectionalEvaluation CurrentMapDifferential
  EllipticDirectionalDerivative.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticHessian.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y NX NY GX GY).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY GX GY).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j X Y NX NY GX GY).
Local Notation J := (@continuous_multilinear_one_evaluation R X Y (Z 1%N)
  NX NY (ev 1%N) (ZN 1%N) (hZ 1%N)).
Variable U : set X.
Local Notation D f := (@current_map_differential R m k U f).

(** Source for [elliptic_first_form_hilbert_bound]: the comparison
    of the operator and Hilbert norms in Federer 1.7.9, p. 35,
    transports the first differential to the Hilbert space of
    Hom used in 5.2.5, pp. 538–539. *)
Lemma elliptic_first_form_hilbert_bound : norm_bounded_linear (ZN 1%N) NH J.
Proof.
exists (Num.sqrt m%:R); split; first exact: sqrtr_ge0.
move=> z.
have he : euclidean_operator_norm (J z) = ZN 1%N z.
  apply: (@norm_operator_unique R X Y NX NY (J z)).
  - exact: continuous_operator_norm_laws (@euclidean_hom_operator_space R m k) (J z).
  - exact: continuous_multilinear_one_norm_laws (hZ 1%N) z.
rewrite -he.
exact: euclidean_hilbert_le_dimension_operator_norm.
Qed.

(** Source for [elliptic_hilbert_differential_class]: smoothness
    of the differential field in the Hilbert norm, used in
    Federer's integration by parts in 5.2.5, p. 539. *)
Theorem elliptic_hilbert_differential_class (f : X -> Y) j :
  norm_class GX GY U f j.+1 -> norm_class GX GH U (D f) j.
Proof.
move=> hf.
have [G [hG hDf]] := @norm_class_derivative_field R X Y NX NY GX GY U f j hf.
have hJG := @norm_class_postcompose_linear R X (Z 1%N) H NX (ZN 1%N) NH GX
  (continuous_multilinear_norm_is_norm GY (hZ 1%N)) GH U G J j
  elliptic_first_form_hilbert_bound hG.
apply: (norm_class_domain_agreement _ hJG)=> x hx.
exact: esym (current_map_differential_unique (hDf x hx)).
Qed.

(** Source for [elliptic_hessian_directional]: Federer 5.2.5,
    p. 539, equality of the two mixed derivative fields used
    to pass the derivative from the map to the test. *)
Theorem elliptic_hessian_directional (f : X -> Y) a :
  norm_class GX GY U f 2%N -> U a ->
  exists Hf : Hom X H,
    has_norm_differential NX NH U (D f) a Hf /\
    forall v, Hf v = D (@elliptic_directional_derivative R m k U v f) a.
Proof.
move=> hf ha.
have [F [hF _]] := @norm_class_higher_fields R X Y NX NY GX GY Z ev ZN hZ U f 2%N hf.
have hFirst x (hx : U x) := hF 1%N (isT : (1 <= 2)%N) x hx.
have hSecond := hF 2%N (leqnn 2) a ha.
have [L [hL hEval]] := @norm_higher_differential_field_step_elim R X Y NX GX Z ev ZN
  U f 1%N (F 1%N) a (F 2%N a) hFirst hSecond.
have hActual x (hx : U x) : D f x = J (F 1%N x).
  apply: current_map_differential_unique.
  exact: ((@norm_higher_differential_first R X Y NX NY GX GY Z ev ZN hZ U f x (F 1%N x)).1 (hFirst x hx)).
pose Hf := hom_comp J L.
exists Hf; split.
- apply: (@norm_differential_domain_agreement R X H NX NH GX U
    (fun x => J (F 1%N x)) (D f) a Hf (fun x hx => esym (hActual x hx))).
  exact: (norm_differential_postcompose GX hL elliptic_first_form_hilbert_bound).
- move=> v; apply: hom_ext=> w.
  pose Jv := ev 1%N [ffun _ : 'I_1 => v].
  have hDirectional := @norm_differential_postcompose R X (Z 1%N) Y NX (ZN 1%N) NY GX U
    (F 1%N) a L Jv hL (@first_derivative_directional_evaluation_bound R X Y NX NY GX GY v).
  have hDActual : has_norm_differential NX NY U
      (@elliptic_directional_derivative R m k U v f) a (hom_comp Jv L).
    apply: (@norm_differential_domain_agreement R X Y NX NY GX U
      (fun x => Jv (F 1%N x)) (@elliptic_directional_derivative R m k U v f)
      a (hom_comp Jv L) _ hDirectional)=> x hx.
    by rewrite (@elliptic_directional_derivativeE R m k U v f x hx) (hActual x hx).
  rewrite (current_map_differential_unique hDActual) !hom_compE.
  change (ev 1%N [ffun _ : 'I_1 => w] (L v) = ev 1%N [ffun _ : 'I_1 => v] (L w)).
  rewrite !hEval.
  exact: (@norm_second_differential_symmetric R X Y NX NY GX GY Z ev ZN hZ U f a (F 2%N a) hSecond w v).
Qed.
End EllipticHessian.
