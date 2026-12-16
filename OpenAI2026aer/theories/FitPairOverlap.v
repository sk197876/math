(** OpenAI (2026), Lemma 7.1. The jet estimate for two fitted minimal graphs *)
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
From OpenAI2026aer Require Import FitAlgebra FitValueSum FitEvaluation FitIdentity FitConcentric.
From OpenAI2026aer Require Import FitCellEquation FitCellMinimal FitSmallGraph FitLinearResidual
  FitChoice FitOrders FitCutoffs.
From OpenAI2026aer Require Import FitPairMetric FitPairInterior FitPairPrice FitHomogeneous FitRows
  FitBootstrap FitGraphSecant FitWiener.
From OpenAI2026aer Require Import FitPairSystem FitPairCentre FitPairRescale GluedJet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitPairOverlap.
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
Local Notation coeff := ({ffun 'I_m -> int} -> C).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation zero := (fun _ : {ffun 'I_m -> int} => (0:C)).

Variables (J0 : nat) (D : R) (cuts : nat -> coeff) (b : coeff)
  (B A inner eps limit alpha : R).
Local Notation rho := (D^-1).
Local Notation t := (J0%:Z).
Local Notation top := (t+1).
Local Notation count := (@aer_fit_gain_order m J0).
Local Notation d0 := (@aer_fit_cutoff_order m J0).
Local Notation rad i := ((i : nat)%:R*rho).
Local Notation field := ('I_l -> coeff).
Local Notation matrix := ('I_m -> 'I_m -> coeff).
Hypotheses (order : (m+4 <= J0)%N) (dp : 0 < D)
  (family : @aer_fit_cutoffs R m d0 rho cuts b B)
  (small : @aer_fit_parameters R m l t count B A inner eps limit alpha).

Local Notation q0 := ((m+2)%:Z).
Local Notation labels := ([the finType of (('I_m * 'I_m)+('I_m * 'I_l))%type]).
Local Notation size := (@aer_fit_secant_size R m l alpha).
Local Notation budget := (@aer_fit_interior_budget R m labels B size (B*B*(B*B))).
Local Notation cost := (@aer_fit_interior_cost R budget count).
Local Notation W := (@aer_fit_wiener R m).
Local Notation diff a b := (fun j k => a j k-b j k).
Local Notation sub a b := (fun k => a k-b k).
Local Notation z := (cuts 88%N).
Local Notation r := (cuts 16%N).
Variables (H X0 Y0 : R).
Local Notation price := (@aer_fit_pair_price R cost.1 H B X0 Y0 (alpha+alpha)).

Local Notation K := (@aer_fit_pair_constant R m l J0 B alpha H X0 Y0).
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Variables (f g : E m -> E l) (a e : field) (x y : E m) (w : E l)
  (r0 t0 s M : R) (k0 : nat) (U0 : set (E m)).
Local Notation height := (M*(t0/s)^+J0.-1).
Local Notation charge := (D* l%:R*K*(M/s^+J0.-1)^+2).
Hypotheses (tp : 0 < t0) (lo : t0 <= r0) (hi : r0 <= 2*t0) (near : N m (x-y) <= r0)
  (large : 2 <= D) (jp : (0 < J0)%N) (high : (k0 <= J0)%N)
  (ac : system (top+2) a alpha) (ec : system (top+2) e alpha)
  (ar : real a) (er : real e)
  (rep1 : forall z0, N m z0 <= rad 80%N -> f (y+(D*t0) *: z0) = w+(D*t0) *: (vec a z0 : E l))
  (rep2 : forall z0, N m z0 <= rad 80%N -> g (y+(D*t0) *: z0) = w+(D*t0) *: (vec e z0 : E l))
  (mf : minimal (ob x (80*r0)) f) (mg : minimal (ob y (80*t0)) g)
  (inside : forall z0, U0 z0 -> norm_domain_interior (N m) U0 z0)
  (ball : forall z0, U0 z0 -> N m (z0-x) <= r0).


Variables (u a0 e0 : coeff) (U A0 : R).
Hypotheses (uc : W (-q0) u U) (mc : W q0 a0 A0) (rc : W q0 e0 H)
  (inv : mul z (mul a0 e0) = z)
  (low : W (-q0) (mul z (sub u a0)) (X0*height))
  (xp : 0 <= X0) (yp : 0 <= Y0) (hp : 0 <= height <= 1).

(** Source for [aer_fit_pair_overlap]: blueprint eq:ce:overlap.
    Minimality holds throughout the common comparison
    ball. The quadratic estimate in the period coordinates
    therefore gives the required jet on the overlap. *)
Theorem aer_fit_pair_overlap :
  (forall k, (k < 60)%N -> forall j0, W (-q0) (mul (cuts k) (mul (diff e a j0) u))
    (Y0*height^+2)) ->
  jet U0 (fun z0 => g z0-f z0) k0 r0 (charge*r0^+(2*J0-1)).
Proof.
move=> moments.
have rp : 0 < rho by rewrite invr_gt0.
have first := @aer_fit_pair_centre R m l T p q frame x y r0 t0 D w tp lo near dp
  f (vec a) mf rep1.
have self : N m (y-y) <= t0 by rewrite subrr inner_norm0 ltW.
have second := @aer_fit_pair_centre R m l T p q frame y y t0 t0 D w tp
  (le_refl _) self dp g (vec e) mg rep2.
have [h0 [hc same]] := @aer_fit_pair_system R m l T p q frame J0 D^-1 cuts b B A
  inner eps limit alpha order rp family small H X0 Y0 e a u a0 e0 U A0 height
  ec ac er ar second first uc mc rc inv low xp yp hp moments.
have le : t+2 <= top+2 by rewrite lerD2r lerDl.
have kp : 0 <= K by rewrite /K /aer_fit_pair_constant addr_ge0 ?normr_ge0.
exact (@aer_fit_pair_rescale R m l D r0 t0 s M K J0 k0 cuts b B f g a e alpha x y w U0
  tp lo hi near dp large kp jp order high family
  (fun j0 => aer_fit_wiener_order le (le_refl _) (ac j0))
  (fun j0 => aer_fit_wiener_order le (le_refl _) (ec j0))
  rep1 rep2 inside ball h0 hc same).
Qed.
End FitPairOverlap.
