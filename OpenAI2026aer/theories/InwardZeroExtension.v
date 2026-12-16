(** OpenAI (2026), Lemma 8.1. The source at the edge of the chart ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval lra ring realfun normedtype.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  NormRegularityLocal ProductInnerDifferential NormBoundedLinearTopology
  InnerMetric InnerNorm InnerCauchy InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound
  HomSpaceTopology NormClassZeroWhole EuclideanDistributionMeasureContext NormPowerScalar
  NormClassOneDirectionalField CoordinateClassSuccessor NormPartialDerivative
  RealMetricBackground RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives
  NormClassOneRestriction NormDifferentialLocal NormDifferentialLocalAgreement.
From OpenAI2026aer Require Import BundleCut MeanHeightCalculus.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardZeroExtension.
Variables (R : realType) (m : nat).
Local Notation V := (R_n R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation line := (real_line_metric R).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation H := (Hom V R^o).
Local Notation D := (@has_real_curve_derivative R).
Local Notation e := (@coordinate_basis R m).


(** Source for [aer_inward_zero_extension]: blueprint eq:in:radialfield.
    The angular factor need only be defined in the open ball.
    The weight and its derivative vanish at the boundary, so
    the product extends by zero with a continuous first derivative. *)
Theorem aer_inward_zero_extension (A : set V) (M : R)
    (f g : V -> R) (F G : V -> H) :
  0 < M ->
  is_norm_class_one_field N abs A f F ->
  is_norm_class_one_field N abs setT g G ->
  (forall x, A x -> `|f x| <= M /\ forall v, `|F x v| <= M*N v) ->
  (forall x, ~ A x -> g x = 0 /\ forall v, G x v = 0) ->
  exists L : V -> H, is_norm_class_one_field N abs setT (fun x => f x*g x) L /\
    forall x v, L x v = F x v*g x + f x*G x v.
Proof.
move=> mp df dg bound zero.
have mn := ltW mp.
have op x (ax : A x) := norm_differential_interior (norm_class_one_differential df ax).
have dgA := norm_class_one_field_open_restriction (fun _ _ => I) op dg.
have [P [dp evalP]] := aer_scalar_field_product df dgA.
pose L x := (g x)*: F x + (f x)*: G x.
have eval x v : L x v = F x v*g x + f x*G x v.
  rewrite /L (linD (hom_eval_linear _)) !(linZ (hom_eval_linear _)).
  change (g x*F x v + f x*G x v = F x v*g x + f x*G x v).
  by rewrite mulrC.
have eqn x (ax : A x) : P x = L x.
  by apply: hom_ext=> v; rewrite eval (evalP _ _ ax).
have off x (ax : ~ A x) v : L x v = 0.
  have [gx gx'] := zero x ax.
  by rewrite eval gx gx' !mulr0 addr0.
have diff x : has_norm_differential N abs setT (fun y => f y*g y) x (L x).
  case: (pselect (A x))=> ax.
    rewrite -(eqn _ ax).
    have [r [rp inner]] := op x ax.
    apply: (@norm_differential_local_agreement R V R^o N abs GN A setT
      (fun y => f y*g y) (fun y => f y*g y) x (P x) r rp).
    + by move=> h hr; split=> // _; apply: inner.
    + by move=> h _ _.
    exact (norm_class_one_differential dp ax).
  have [gx gx'] := zero x ax.
  constructor.
  - by exists 1; split=> //; exact: ltr01.
  - exists 0; split; first exact: lexx.
    by move=> v; rewrite (off x ax) normr0 mul0r.
  - move=> eps ep.
    have pos := divr_gt0 ep mp.
    have [r [rp rem]] := norm_differential_remainder
      (norm_class_one_differential dg (a := x) I) pos.
    exists r; split=> // h _ hr.
    rewrite (off x ax) gx mulr0 !subr0 normrM.
    case: (pselect (A (x+h)))=> ay; last first.
      by rewrite (zero _ ay).1 normr0 mulr0; apply: mulr_ge0 (ltW ep) (inner_norm_nonnegative _ _).
    have rem' := rem h I hr.
    rewrite gx gx' !subr0 in rem'.
    apply: (le_trans (ler_wpM2r (normr_ge0 _) (bound _ ay).1)).
    apply: (le_trans (ler_wpM2l mn rem')).
    by rewrite mulrA [M * _]mulrC divfK ?gt_eqF.
exists L; split=> //.
constructor.
- move=> x _; split; first exact (norm_differential_interior (diff x)).
  move=> eps ep; exact (norm_differential_continuous_at GA (diff x) ep).
- by move=> x _; exact (diff x).
- move=> x _ eps ep.
  case: (pselect (A x))=> ax.
    have [r [rp inner]] := op x ax.
    have [s [sp cont]] := norm_class_one_continuity dp ax ep.
    exists (Num.min r s); split; first by rewrite lt_min rp sp.
    move=> h _; rewrite lt_min=> /andP[hr hs] v.
    rewrite -(eqn _ ax) -(eqn _ (inner _ hr)).
    exact (cont _ (inner _ hr) hs v).
  have [gx gx'] := zero x ax.
  pose p := eps / (M + M).
  have pp : 0 < p by rewrite /p divr_gt0 ?addr_gt0.
  have [r [rp val]] := norm_differential_continuous_at GA
    (norm_class_one_differential dg (a := x) I) pp.
  have [s [sp der]] := norm_class_one_continuity dg (a := x) I pp.
  exists (Num.min r s); split; first by rewrite lt_min rp sp.
  move=> h _; rewrite lt_min=> /andP[hr hs] v.
  rewrite (linB (hom_eval_linear _)) (off _ ax) subr0.
  case: (pselect (A (x+h)))=> ay; last first.
    by rewrite (off _ ay) normr0; apply: mulr_ge0 (ltW ep) (inner_norm_nonnegative _ _).
  have small := val _ I hr.
  rewrite gx subr0 in small.
  have change0 := der _ I hs v.
  rewrite (linB (hom_eval_linear _)) gx' subr0 in change0.
  have [fy fy'] := bound (x+h) ay.
  rewrite eval; apply: (le_trans (ler_normD _ _)).
  rewrite !normrM.
  apply: (le_trans (lerD (ler_pM (normr_ge0 _) (normr_ge0 _) (fy' v) (ltW small))
    (ler_pM (normr_ge0 _) (normr_ge0 _) fy change0))).
  have sum : M*N v* p + M*(p*N v) = p*(M+M)*N v by ring.
  by rewrite sum /p divfK ?gt_eqF ?addr_gt0.
Qed.
End InwardZeroExtension.
