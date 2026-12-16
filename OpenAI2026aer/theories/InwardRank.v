(** OpenAI (2026), Lemma 8.1. The radial part of the projected derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialDirectional
  InnerNorm InnerMetric InnerProductUP InnerProductLaws HomInner
  HomInnerCoordinates AdjointUP Adjoint OrthonormalFamilies TraceDefinition TraceCyclic
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates EuclideanHomOperator EuclideanLinearJacobian EuclideanLinearMaps
  TangentConeUP ScalarNormalizationRegularity NormDifferentialArithmetic NormDifferentialLinear.
From Federer Require Import NormCoordinateSystemUP NormCoordinateTangent
  ContinuousOperatorUP NormOperatorNormUP NormRegularityBilinear.
From OpenAI2026aer Require Import OperatorCalculus ChartJacobian.

From Federer Require Import NormDifferentialScalarProduct NormDifferentialLocal
  ProductInnerDifferential TraceDefinition.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann AllardFiniteTangentProjector
  AllardFiniteMeanCurvature.
From Federer Require Import EuclideanSubmanifoldUP EllipticScalarGradient.
From OpenAI2026aer Require Import ShapeTrace.
From MK2 Require Import HeightCurvatureSecondForm.
From Simon1983 Require Import ChartTangentDifferential WeightedCoordinateDivergence.
From OpenAI2026aer Require Import ChartCoordinates ChartTrace CoordinateTest
  FieldLocalisation CoordinateGradient TangentTensor.
From Federer Require Import HomOperatorNorm HomNormBound InnerCauchy.
From Federer Require Import NormMetric NormRegularityLocal
  NormClassOneRestriction NormClassOneActualField InnerNormInequalities NormCompactFunctionBound
  NormBoundedLinearTopology EuclideanDistributionMeasureContext.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardRank.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation V := (R_n R n).
Local Notation H := (Hom E V).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hA).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation ON := (@euclidean_operator_norm R m n).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation J := (@euclidean_linear_jacobian R m n m).
Local Notation NV := (inner_norm hB).
Local Notation GV := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hA).
Local Notation Y := (inner_metric_space hB).
Local Notation OI := (@euclidean_operator_norm R n m).
Local Notation GI := (@euclidean_operator_norm_is_norm R n m).
Local Notation op d s := (continuous_operator_norm_laws
  (@euclidean_hom_operator_space R d s)).
Local Notation H1 := (Hom V V).
Local Notation A := (@euclidean_operator_norm R n n).
Local Notation GA0 := (@euclidean_operator_norm_is_norm R n n).
Local Notation laws := (continuous_operator_norm_laws (@euclidean_hom_operator_space R n n)).


(** Source for [aer_inward_rank_map]: blueprint eq:in:radialfield.
    Construct the rank one operator from the scalar weight and
    the radial direction. *)
Lemma aer_inward_rank_map (a : R) (u : V) :
  exists D : H1, forall v, D v = (a*B u v) *: u.
Proof.
pose f v := (a*B u v) *: u.
have lin : linear f.
  move=> c v w; rewrite /f /= (bilDr (inner_bilinear hB)) (inner_scaler hB)
    mulrDr scalerDl scalerA mulrCA.
  done.
by exists (@HomMap R V V f (asboolT lin)).
Qed.

(** Source for [aer_inward_rank_norm]: blueprint eq:in:radialfield.
    The norm of the radial operator is at most the absolute
    value of its coefficient. *)
Lemma aer_inward_rank_norm (a : R) (u : V) (D : H1) :
  NV u <= 1 -> (forall v, D v = (a*B u v) *: u) -> A D <= `|a|.
Proof.
move=> unit eval.
apply: (norm_operator_least (laws D) (normr_ge0 _))=> v.
rewrite eval inner_normZ normrM.
apply: (le_trans (ler_piMr (mulr_ge0 (normr_ge0 _) (normr_ge0 _)) unit)).
apply: (ler_wpM2l (normr_ge0 _)).
exact (le_trans (inner_cauchy hB _ _) (ler_piMl (inner_norm_nonnegative hB v) unit)).
Qed.

(** Source for [aer_inward_rank_error]: blueprint eq:in:radialfield.
    Apply the tangential projection to the two terms in the
    product rule. The derivative of the scalar coefficient costs
    one inverse radius, cancelled by the radial vector. *)
Theorem aer_inward_rank_error (c r q F : R) (T : V) (C : Hom V E)
    (P D L D1 : H1) (g b : E -> R) :
  0 <= c -> 0 < r -> 0 <= q ->
  (forall v, NV (P v) <= NV v) ->
  (forall v, N (C v) <= c*NV v /\ NV (L v) <= c*NV v) ->
  NV T <= c*r ->
  (forall v, D v = g (C v) *: T + F *: L v) ->
  `|F| <= q -> (forall w, `|g w - b w| <= q/r*N w) ->
  (forall v, b (C (P v)) *: T = D1 v) ->
  (forall v, P (D1 v) = D1 v) ->
  NV (F *: T) <= c*q*r /\
  A (hom_comp P (hom_comp D P) - D1) <= (c*c+c)*q.
Proof.
move=> cn rp qn proj bounds size rule value grad principal fixed.
split.
- have eqn : c*q*r = q*(c*r) by ring.
  rewrite inner_normZ eqn.
  exact (ler_pM (normr_ge0 _) (inner_norm_nonnegative hB _) value size).
have ap := mulr_ge0 (addr_ge0 (mulr_ge0 cn cn) cn) qn.
apply: (norm_operator_least (laws _) ap)=> v.
pose w := C (P v).
have sub :
    (hom_comp P (hom_comp D P)-D1) v = P ((g w-b w) *: T + F *: L (P v)).
  rewrite (linB (hom_eval_linear _)) !hom_compE rule scalerBl addrAC
    (linB (hom_linear _)) /w principal fixed.
  done.
rewrite sub; apply: (le_trans (proj _)).
apply: (le_trans (inner_norm_triangle hB _ _)).
have [cap der] := bounds (P v).
have vc := ler_wpM2l cn (proj v).
have gw := le_trans (grad w) (ler_wpM2l (divr_ge0 qn (ltW rp)) (le_trans cap vc)).
rewrite !inner_normZ.
apply: (le_trans (lerD
  (ler_pM (normr_ge0 _) (inner_norm_nonnegative hB _) gw size)
  (ler_pM (normr_ge0 _) (inner_norm_nonnegative hB _) value (le_trans der vc)))).
have eqn : q/r*(c*NV v)*(c*r)+q*(c*NV v) =
    (c*c*(r^-1*r)+c)*q*NV v by ring.
by rewrite eqn (mulVf (lt0r_neq0 rp)) mulr1.
Qed.

(** Source for [aer_inward_horizontal_norm]: blueprint eq:in:thinmass.
    Restore the radial term after estimating the remainder. *)
Lemma aer_inward_horizontal_norm (D D1 : H1) (L h w : R) :
  0 <= L -> h <= 1 -> 0 <= w -> A D1 <= w ->
  A (D-D1) <= L*h*w -> A D <= (1+L)*w.
Proof.
move=> ln small wn rank rem.
have tri := real_seminorm_triangle GA0.1 (D-D1) D1.
rewrite subrK in tri.
apply: (le_trans tri).
rewrite mulrDl mul1r [w+_]addrC.
exact (lerD (le_trans rem (ler_wpM2r wn (ler_piMr ln small))) rank).
Qed.
End InwardRank.
