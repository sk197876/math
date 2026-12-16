(** OpenAI (2026), Lemma 7.1. The minimal graph equation on a physical fitting ball *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal ereal topology ring.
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
From OpenAI2026aer Require Import GluedGraphCoordinates GluedGraphTangent GluedMean GluedTangentProjection FitProjectionMatrix FitGramFormula FitProjectionTrace FitProjectionComplex FitMeanTrace GluedMinimal
  FitWeight FitWiener FitCharacter FitConjugate FitIteration FitMatrix FitMetric FitMetricReal
  FitLaplacian FitGraphJets FitMinimalEquation FitGraphReality FitRealIteration FitVector FitColumns.
From Federer Require Import NormRegularityLocal.
From Federer Require Import ComplexScalarUP ComplexScalarSealed ComplexScalarLaws.
From Federer Require Import CoordinateProjection EuclideanCoordinateTopology.
From Federer Require Import CoveringFamilyUP MetricClosedBalls NormDifferentialLocal NormDifferentialDirectional.
From OpenAI2026aer Require Import FailureAffineMinimal FitGraphMinimal.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitCellMinimal.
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
Local Notation P := [the lmodType R of (H*J)%type].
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
Local Notation Id := (hom_of_linear (linear_id (E m))).
Local Notation L := (fun z : P => j + hom_comp i z.1).
Local Notation Q := (@aer_glued_projection R m l T p q frame).
Local Notation h z v := (p (Q z v)).
Local Notation ip d := (@euclidean_inner_product R d).
Local Notation bil d := (inner_bilinear (IP d)).
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation re := (@ComplexScalars.re R).
Local Notation lift := (map_mx emb).
Local Notation V := (@aer_fit_function R m).
Local Notation system := (@aer_fit_system R m 'I_l).
Local Notation real := (@aer_fit_real_system R m 'I_l).
Local Notation grad := (@aer_fit_slope R m l).
Local Notation hess := (@aer_fit_hessian R m l).
Local Notation ev := (@aer_fit_matrix_value R m).
Local Notation vec := (@aer_fit_vector R m l).
Local Notation equation := (@aer_fit_nonlinear R m l).
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).
Local Notation evS := (@aer_fit_slope_matrix R m l).
Local Notation evD := (@aer_fit_hessian_matrix R m l).


Local Notation chart := (@aer_glued_fields R (E m) (E l) (N m) (N l)
  (GN m) (ON m l) OJ (GO m l) GJ).
Local Notation ob := (@metric_open_ball R (X m)).


(** Source for [aer_fit_minimal_restrict]: blueprint ce:fit.
    Only values on an open subdomain enter the minimal
    graph equation. *)
Lemma aer_fit_minimal_restrict (A B : set (X m)) (f g : E m -> E l) :
  minimal A f -> open B -> B `<=` A ->
  (forall z, B z -> f z = g z) -> minimal B g.
Proof.
move=> [F [M [D [[fc mc df dm dd] zero]]]] openB sub same.
have inside x (bx : B x) := (norm_domain_interior_neighbourhood (GN m) B x).2
  ((inner_norm_openP (IP m) B).1 openB x bx).
exists F,M,D; split; last by move=> x bx; exact (zero x (sub x bx)).
split.
- exact (norm_class_open_restriction sub inside fc).
- exact (norm_class_open_restriction sub inside mc).
- move=> x bx; apply: (norm_differential_domain_agreement (GN m) same).
  exact (norm_differential_restrict sub (inside x bx) (df x (sub x bx))).
- move=> x bx; exact (norm_differential_restrict sub (inside x bx) (dm x (sub x bx))).
move=> x bx; exact (norm_differential_restrict sub (inside x bx) (dd x (sub x bx))).
Qed.

Variables (f g : E m -> E l) (y : E m) (b : E l) (D ell a : R).
Local Notation t := (D*ell).
Local Notation rho := (D^-1).
Hypotheses (dp : 0 < D) (ep : 0 < ell).

(** Source for [aer_fit_cell_ball]: blueprint ce:fit.
    In units of the period the domain is always the
    same ball centred at zero. *)
Lemma aer_fit_cell_ball :
  [set x | ob y (a*ell) (y+t *: x)] = ob 0 (a*rho).
Proof.
apply/seteqP; split=> x.
all: rewrite /metric_open_ball /mkset /= (metric_sym (y:X m)) (metric_sym (0 : X m))
  !inner_metric_distanceE addrAC subrr add0r subr0 inner_normZ
  (ger0_norm (ltW (mulr_gt0 dp ep))) [t*_]mulrAC (ltr_pM2r ep)
  [D*_]mulrC ltr_pdivlMr //.
all: by [].
Qed.

(** Source for [aer_fit_rescale_minimal]: blueprint ce:fit.
    Translation and a common change of length in base
    and fibre preserve the equation in either direction. *)
Theorem aer_fit_rescale_minimal :
  (forall z, N m z < a*rho -> f (y+t *: z) = b+t *: g z) ->
  (minimal (ob y (a*ell)) f <-> minimal (ob 0 (a*rho)) g).
Proof.
move=> repr.
rewrite (@aer_failure_affine_minimal R m l T p q frame (ob y (a*ell)) f t y b
    (mulr_gt0 dp ep)) aer_fit_cell_ball.
have same z (bz : ob 0 (a*rho) z) : t^-1 *: (f (y+t *: z)-b) = g z.
  rewrite /metric_open_ball /mkset (metric_sym (0:X m)) inner_metric_distanceE subr0 in bz.
  by rewrite (repr z bz) addrAC subrr add0r scalerA mulVf
    ?(gt_eqF (mulr_gt0 dp ep)) // scale1r.
have op0 := @metric_open_ball_open R (X m) 0 (a*rho).
split=> local.
- exact (aer_fit_minimal_restrict local op0 (fun _ hx => hx) same).
exact (aer_fit_minimal_restrict local op0 (fun _ hx => hx) (fun x hx => esym (same x hx))).
Qed.
End FitCellMinimal.
