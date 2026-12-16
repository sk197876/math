(** OpenAI (2026), Lemma 7.1. Control of the slope on smaller fitting cylinders *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitPriorLipschitz.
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

Variables (f : E m -> E l) (k : nat) (C s : R).
Local Notation diff := (@has_norm_differential R (E m) (E l) (N m) (N l) setT).
Hypotheses (k3 : (3 <= k)%N) (cn : 0 <= C) (sp : 0 < s) (jf : jet setT f k s (C*s)).


(** Source for [aer_fit_prior_lipschitz]: blueprint ce:fit.
    Apply the first and second derivative estimates in
    the initial units. The change of slope keeps the ratio
    of the current radius to the initial radius. *)
Theorem aer_fit_prior_lipschitz :
  exists F : E m -> H, [ /\ (forall x, diff f x (F x)),
    (forall x, ON m l (F x) <= C) &
    forall x y, N l (f x-f y) <= C*N m (x-y) /\
      ON m l (F x-F y) <= C*(N m (x-y)/s) ].
Proof.
pose g (z : E m) := s^-1 *: f (s*:z).
pose coord (x : E m) := s^-1 *: x.
have ip : 0 < s^-1 by rewrite invr_gt0.
have ne := lt0r_neq0 sp.
have jg : jet setT g k 1 C.
  have normalized := @aer_failure_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)
    setT f k s (C*s) s^-1 ip jf.
  by rewrite invrK (mulVf ne) mulrCA (mulVf ne) mulr1 in normalized.
have cf := norm_class_lower k3 jg.1.
have [L [M [D fld]]] := @aer_glued_fields_exist R (E m) (E l) (N m) (N l)
  (GN m) (GN l) (ON m l) OJ (GO m l) GJ (op m l) oj setT g cf.
have bd := @aer_failure_jet_bounds R (E m) (E l) (N m) (N l) (GN m) (GN l)
  (ON m l) OJ (GO m l) GJ (op m l) oj setT g k C L M D k3 cn jg fld.
have cv : @is_inner_convex R (E m) setT by [].
have lip := @aer_failure_lipschitz R m l setT g k C L M D cv k3 cn jg fld.
have back x : g (coord x) = s^-1 *: f x by rewrite /g /coord scalerA mulfV // scale1r.
exists (fun x => L (coord x)); split.
- move=> x.
  have [_ _ dg _ _] := fld.
  have pull := @aer_base_preimage_differential R (E m) (E l) (N m) (N l)
    (GN m) (GN l) 0 s^-1 setT g x _ (dg _ I).
  have same : (fun z => s *: g (aer_base_dilation 0 s^-1 z)) = f.
    apply: funext=> z; rewrite /aer_base_dilation addr0.
    by rewrite (back z) scalerA mulfV // scale1r.
  have out := norm_differential_scale (GN m) (GN l) s pull.
  by rewrite same /aer_base_dilation addr0 scalerA mulfV // scale1r in out.
- by move=> x; have [bound _ _ _] := bd (coord x) I.
move=> x y; have [a0 a1] := lip (coord y) (coord x) I I.
have radius : N m (coord x-coord y) = N m (x-y)/s
  by rewrite /coord -scalerBr inner_normZ (ger0_norm (ltW ip)) mulrC.
rewrite radius in a0 a1; split=> //.
rewrite !back -scalerBr inner_normZ (ger0_norm (ltW ip)) mulrC mulrA in a0.
by rewrite (ler_pM2r ip) in a0.
Qed.
End FitPriorLipschitz.
