(** OpenAI (2026), Lemma 7.1. Equality of the physical and rescaled slope fields *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness FiniteCoordinates OrthogonalMaps EuclideanRectangularAdjoint
  NormCoordinateSystemUP NormDifferentialUP NormClassOneUP SubmanifoldChartsUP SubmanifoldEquivalences
  RealNormUP NormMetric NormRegularity NormRegularityOperations NormRegularityLinearMaps NormBoundedLinearTopology
  NormLinearIsometryInverse NormFiniteLinearBound NormOpenDomainLaws NormSectionShearUP NormSectionShear
  EuclideanSubmanifoldUP FiniteInnerSmoothSubmanifoldUP SmoothDiffeomorphismPlaneSection
  InnerNormTopologyAdapters NormOpenPreimage NormClassZeroTopology NormDifferentialArithmetic
  CurrentMapDifferential EuclideanHomInnerCharts.
From Allard Require Import AllardGrassmann.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame ComparisonOrthogonalChart.
From Federer Require Import AdjointLaws AdjointUP InnerProductUP
  NormDifferentialLocal NormDifferentialFiniteCalculus NormDifferentialLinear.

From Federer Require Import InnerConvex SubmanifoldCoordinateParametrisation
  SubmanifoldParametrisationStraightening NormCoordinateTangent.
From Allard Require Import AllardFiniteTangentProjector.
From Federer Require Import EuclideanHomOperator EuclideanHomRegularity ContinuousOperatorUP
  NormOperatorNormUP HomSpaceNormTopology LinearBasis HomInner HomSpaceTopology.
From Allard Require Import AllardHomInnerProduct AllardProjectionFormula AllardProjectionSmooth.
From OpenAI2026aer Require Import GluedOperator GluedProduct GluedJetPair
  GluedJetSubstitution OperatorCalculus.
From Federer Require Import NormRegularityFiniteSum.
From OpenAI2026aer Require Import GluedProjection.
From OpenAI2026aer Require Import GluedGraphCoordinates GluedGraphTangent GluedMean.
From Federer Require Import NormDifferentialChain NormDifferentialDirectional
  CriticalRelativeDifferentialLaws RelativeClassUP.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From OpenAI2026aer Require Import GluedTangentProjection TangentRegularity
  TangentTensor TensorTrace MeanField.
From Federer Require Import NormDifferentialConvexBound NormDifferentialSubtraction
  InnerClosedBallConvex MetricClosedBalls.
From OpenAI2026aer Require Import GluedJet FailureJetBounds.
From OpenAI2026aer Require Import BaseDilation FailureJet FailureTaylor.
From Federer Require Import EuclideanCoordinateMetric InnerNormInequalities NormDifferentialLocal NormDifferentialDirectional
  NormDifferentialArithmetic NormDifferentialSubtraction NormDifferentialLinear.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitPriorDerivative.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Hypothesis frame : mk2_8_2_projections T p q.
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation H := (Hom (E m) (E l)).
Local Notation J := (Hom (E m) H).
Local Notation P := [the lmodType R of (H* J)%type].
Local Notation ON d s := (@euclidean_operator_norm R d s).
Local Notation GO d s := (@euclidean_operator_norm_is_norm R d s).
Local Notation op d s := (continuous_operator_norm_laws
  (@euclidean_hom_operator_space R d s)).
Local Notation he d := (@coordinate_basisP R d).
Local Notation e d := (@coordinate_basis R d).
Local Notation GH d s := (inner_norm_real_norm (@euclidean_hom_inner_productP R d s)).
Local Notation OJ := (@aer_glued_operator_norm R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation GJ := (@aer_glued_operator_metric R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation oj := (@aer_glued_operator_laws R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation NP := (@aer_glued_product_norm R H J (ON m l) OJ).
Local Notation GP := (@aer_glued_product_metric R H J (ON m l) OJ (GO m l) GJ).
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation fields := (@aer_glued_fields R (E m) (E l) (N m) (N l) (GN m)
  (ON m l) OJ (GO m l) GJ).


Variables (f g : E m -> E l) (F G0 : E m -> H) (y : E m) (t rho : R).
Local Notation diff := (@has_norm_differential R (E m) (E l) (N m) (N l) setT).
Hypotheses (tp : 0 < t) (df : forall x, diff f x (F x))
  (dg : forall x, diff g x (G0 x))
  (repr : forall z, N m z <= rho -> f (y+t *: z) = f y+t *: g z).
Local Notation coord := (fun x : E m => t^-1 *: (x-y)).


(** Source for [aer_fit_prior_derivative]: blueprint ce:fit.
    The two factors of the scale cancel when differentiating
    the local representative. Uniqueness is needed only
    inside the ball where it represents the physical graph. *)
Lemma aer_fit_prior_derivative x :
  N m (coord x) < rho -> G0 (coord x) = F x.
Proof.
move=> near.
pose u z := t^-1 *: (f (aer_base_dilation y t z)-f y).
pose B := [set z : E m | N m z < rho].
have inside : norm_domain_interior (N m) B (coord x).
  exists (rho-N m (coord x)); split; first by rewrite subr_gt0.
  move=> v small; apply: le_lt_trans (inner_norm_triangle (IP m) _ _) _.
  by rewrite addrC -ltrBrDr.
have der := @aer_base_preimage_differential R (E m) (E l) (N m) (N l)
  (GN m) (GN l) y t setT f (coord x) _ (df _).
have db := norm_differential_constant (GN m) (GN l) (f y) (norm_differential_interior der).
have du := norm_differential_scale (GN m) (GN l) t^-1
  (norm_differential_subtract (GN m) (GN l) der db).
have atx : aer_base_dilation y t (coord x) = x
  by rewrite /aer_base_dilation scalerA mulfV ?(gt_eqF tp) // scale1r subrK.
rewrite atx subr0 scalerA mulVf ?(gt_eqF tp) // scale1r in du.
have local : has_norm_differential (N m) (N l) B u (coord x) (F x) :=
  norm_differential_restrict (fun _ _ => I) inside du.
have same z (bz : B z) : u z = g z.
  by rewrite /u /aer_base_dilation [t*:z+y]addrC (@repr z (ltW bz)) addrAC subrr add0r
    scalerA mulVf ?(gt_eqF tp) // scale1r.
exact (norm_differential_unique (GN m) (GN l)
  (norm_differential_restrict (fun _ _ => I) inside (dg _))
  (norm_differential_domain_agreement (GN m) same local)).
Qed.

Variables (C s ell : R).
Hypotheses (cn : 0 <= C) (sp : 0 < s) (small : C <= 1)
  (bd : forall x, ON m l (F x) <= C)
  (lip : forall x z, ON m l (F x-F z) <= C*(N m (x-z)/s)).

(** Source for [aer_fit_prior_slope]: blueprint ce:fit.
    Compare the fixed lift at the centre with the moving
    lift on the cylinder. The resulting errors are summable
    over the dyadic scales. *)
Theorem aer_fit_prior_slope x :
  N m (coord x) < rho -> N m (x-y) <= 120*ell ->
  forall d, N l (G0 (coord x) (e m d)) <= 1 /\
    N l (F y (e m d)-G0 (coord x) (e m d)) <= C*(120*ell/s).
Proof.
move=> nx dist d; rewrite (aer_fit_prior_derivative nx).
have eval0 (L : H) : N l (L (e m d)) <= ON m l L.
  by have := norm_operator_bound (op m l L) (e m d); rewrite euclidean_coordinate_unit_norm mulr1.
split; first exact (le_trans (eval0 _) (le_trans (bd x) small)).
rewrite -(linB (hom_eval_linear _)).
apply: le_trans (eval0 _) _; apply: le_trans (lip y x) _.
rewrite -inner_normN opprB.
have ip : 0 <= s^-1 by rewrite invr_ge0 ltW.
exact (ler_wpM2l cn (ler_wpM2r ip dist)).
Qed.
End FitPriorDerivative.
