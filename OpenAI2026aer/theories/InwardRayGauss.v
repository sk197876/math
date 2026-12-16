(** OpenAI (2026), Proposition 7.4. Gauss’ lemma in a radial chart *)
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
From Federer Require Import NormMetric NormRegularityLocal
  NormClassOneRestriction NormClassOneActualField InnerNormInequalities NormCompactFunctionBound
  NormBoundedLinearTopology EuclideanDistributionMeasureContext.

From Federer Require Import TangentIsometryPartialJacobian OrthogonalMaps InnerNormDifferential.
From OpenAI2026aer Require Import InwardChartRadius BaseDistance.

From Federer Require Import NormedCurveDerivativeUP NormDifferentialBilinearProduct
  NormBilinearDifferentialAlgebra NormBoundedBilinearUP InnerCauchy.
From OpenAI2026aer Require Import InwardIsometry.
From Federer Require Import OrthogonalInjectionSpaces.
From OpenAI2026aer Require Import InwardSecondOrder.
From Federer Require Import CriticalManifoldClassLaws RelativeClassUP.
From OpenAI2026aer Require Import TangentRegularity VariationContinuity
  InwardAcceleration InwardGauss InwardSecondProjection.
From Federer Require Import ContinuousMultilinearUP ContinuousMultilinearNorm
  ContinuousMultilinearOne ContinuousMultilinearSealed ContinuousMultilinearBilinearLift
  NormRegularityDerivativeField.
From Federer Require Import NormDifferentialConvexBound NormedPrimitiveCell
  NormOpenDomainLaws NormDifferentialChain NormHigherCurveDerivativeUP.
From OpenAI2026aer Require Import InwardRayConstant.
From Federer Require Import NormDifferentialSubtraction.
From OpenAI2026aer Require Import InwardRaySpeed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardRayGauss.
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
Local Notation OV := (@euclidean_operator_norm R n n).
Local Notation G1 := (@euclidean_operator_norm_is_norm R n n).
Local Notation B0 := (@euclidean_inner_product R m).

Variable A : set E.
Local Notation diff f x L := (has_norm_differential N abs A f x L).
Local Notation Id := (hom_of_linear (linear_id E)).

Variables (M : E -> H) (D : E -> Hom E H).
Hypotheses (der : forall x, A x -> has_norm_differential N ON A M x (D x))
  (ray : forall x, A x -> forall t : R, 0 <= t <= 1 -> A (t *: x))
  (initial : forall x, B (M 0 x) (M 0 x) = B0 x x)
  (orth : forall x, A x -> forall w, B (D x x x) (M x w) = 0)
  (sym : forall x, A x -> forall u v, D x u v = D x v u).
Local Notation field := (fun x => M x x).
Local Notation energy := (fun x => B (field x) (field x)).
Local Notation normsq := (fun x => B0 x x).
Local Notation speed := (@aer_inward_ray_speed R m n A M D der ray initial orth).


(** Source for [aer_inward_energy_derivative]: blueprint ce:weights.
    Differentiate the squared speed with respect to the initial
    velocity, keeping the time equal to one. *)
Lemma aer_inward_energy_derivative x :
  A x -> forall w, B (D x w x + M x w) (M x x) = B0 w x.
Proof.
move=> ax w.
have dd := @der _ ax.
have di := @aer_inward_ray_identity R m A x (norm_differential_interior dd).
have [P [dp rule]] := @aer_apply_differential R E V N NV GN GV ON GO (op m n)
  E N GN A M id _ _ _ dd di.
have [K [dk vk]] := @aer_inward_ray_product R m n A field field x P P dp dp.
have [L [dl vl]] := @aer_inward_ray_product R m m A id id x Id Id di di.
have de := @norm_differential_domain_agreement R E R^o N abs GN A energy normsq
  x K (fun y ay => speed ay) dk.
have eqn := congr1 (fun F : Hom E R^o => F w) (norm_differential_unique GN GA de dl).
rewrite vk vl rule in eqn.
change (B (D x w x + M x w) (M x x) + B (M x x) (D x w x + M x w)
  = B0 w x + B0 x w) in eqn.
rewrite (inner_symmetric hB (M x x)) (inner_symmetric hA x) in eqn.
by lra.
Qed.

(** Source for [aer_inward_energy_pair]: blueprint ce:weights.
    The second differential is symmetric. The acceleration
    term in the radial derivative pairs to zero with every
    tangent vector. *)
Lemma aer_inward_energy_pair x w t :
  A x -> 0 < t <= 1 ->
  let y := t *: x in
  B (D y x y + M y x) (M y w) + B (M y y) (D y x w) = B0 x w.
Proof.
move=> ax /andP[tp t1] y.
have ay : A y := @ray _ ax t (introT andP (conj (ltW tp) t1)).
have eqn := aer_inward_energy_derivative ay w.
have nil : B (D y x y) (M y w) = 0.
  rewrite [D y x y](linZ (hom_linear _)) (inner_scalel hB).
  by rewrite (@aer_inward_ray_normal R m n A M D ray orth x w t ax
    (introT andP (conj tp t1))) mulr0.
have scaled : B (M y y) (D y x w) = B (D y w y) (M y x).
  rewrite (@sym y ay x w) [M y y](linZ (hom_linear (M y)))
    [D y w y](linZ (hom_linear (D y w))) !(inner_scalel hB).
  by rewrite (inner_symmetric hB).
have rel : B (D y w y + M y w) (M y x) = B0 w x.
  apply: (mulfI (lt0r_neq0 tp)).
  by rewrite -(inner_scaler hB) -(linZ (hom_linear (M y))) -(inner_scaler hA).
rewrite (bilDl (inner_bilinear hB)) nil add0r (inner_symmetric hB (M y x))
  (inner_symmetric hA x) -rel (bilDl (inner_bilinear hB)) addrC.
by rewrite scaled.
Qed.

(** Source for [aer_inward_ray_gauss]: blueprint ce:weights.
    Integrate the derivative of the radial scalar product
    along each ray. This proves Gauss’ identity. *)
Theorem aer_inward_ray_gauss x :
  A x -> forall w, B (M x x) (M x w) = B0 x w.
Proof.
move=> ax w.
pose f := fun y => B (M y y) (M y w) - B0 y w.
have same : f x = f 0.
  apply: (@aer_inward_ray_constant R E N GN A x f)=> t unit.
  pose y := t *: x.
  have ay : A y := @ray _ ax t unit.
  have dd := @der _ ay.
  have inside := norm_differential_interior dd.
  have di := @aer_inward_ray_identity R m A y inside.
  have dc := @norm_differential_constant R E E N N GN GN A y w inside.
  have [P [dp vp]] := @aer_apply_differential R E V N NV GN GV ON GO (op m n)
    E N GN A M id _ _ _ dd di.
  have [Q [dq vq]] := @aer_fixed_differential R E V N NV GN GV ON GO (op m n)
    E N GN A M _ _ w dd.
  have [K [dk vk]] := @aer_inward_ray_product R m n A field (fun z => M z w) y P Q dp dq.
  have [L [dl vl]] := @aer_inward_ray_product R m m A id (fun _ => w) y Id 0 di dc.
  exists (K-L); split; first exact (norm_differential_subtract GN GA dk dl).
  move=> tp; rewrite (linB (hom_eval_linear _)) vk vl vp vq hom_zeroE
    (lin0 ((inner_bilinear hA).2 _)) addr0.
  change (B (D y x y + M y x) (M y w) + B (M y y) (D y x w) - B0 x w = 0).
  by rewrite (@aer_inward_energy_pair x w t ax (introT andP (conj tp (andP unit).2))) subrr.
rewrite /f (lin0 (hom_linear _)) (lin0 ((inner_bilinear hB).1 _))
  (lin0 ((inner_bilinear hA).1 _)) subrr in same.
by apply/eqP; rewrite -subr_eq0 same.
Qed.
End InwardRayGauss.
