(** OpenAI (2026), Lemma 7.1. The minimal graph correction on a fitting ball *)
From mathcomp Require Import all_boot all_order all_algebra finmap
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
From Federer Require Import ComplexModulus.
From OpenAI2026aer Require Import FitLocalImprovement FitProjectedPair FitGraphFlux FitFields
  FitProjectedData FitConjugate FitStar FitWiener.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitCellSolution.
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

Variables (J0 : nat) (rho : R) (cuts : nat -> coeff) (b : coeff)
  (B A inner eps limit alpha : R).
Local Notation t := (J0%:Z).
Local Notation top := (t+1).
Local Notation count := (@aer_fit_gain_order m J0).
Local Notation d0 := (@aer_fit_cutoff_order m J0).
Local Notation rad i := ((i : nat)%:R*rho).
Local Notation field := ('I_l -> coeff).
Local Notation matrix := ('I_m -> 'I_m -> coeff).
Hypotheses (order : (m+4 <= J0)%N) (rp : 0 < rho)
  (family : @aer_fit_cutoffs R m d0 rho cuts b B)
  (small : @aer_fit_parameters R m l t count B A inner eps limit alpha).

Local Notation W := (@aer_fit_wiener R m).
Local Notation star := (@aer_fit_conjugate R m).
Local Notation mag := (@complex_modulus R).
Local Notation low := (-((m+2)%:Z)).
Local Notation z := (cuts 88%N).
Local Notation plus f g := (fun r k => f r k+g r k).
Local Notation sub a b := (fun k => a k-b k).
Local Notation update := (@aer_fit_improvement_cost R m l J0 B A inner eps alpha).
Local Notation sizes := (@aer_fit_pair_cost R m l eps count B B A).
Local Notation reciprocal := (2*(2*B/inner)).
Variables (Y : matrix) (f : field) (data : @aer_fit_fields R m l) (amp : R).
Local Notation Z := (@aer_fit_graph_flux R m l f Y).
Local Notation u := (aer_fit_field_mass data).
Local Notation U := (aer_fit_field_height data).
Hypotheses (ap : 0 <= A) (scale : rad 128%N <= 1)
  (range : 0 <= amp <= 1) (tiny : 0 <= amp <= limit)
  (room : alpha/2+update.1*amp <= alpha)
  (prior : system (top+2) f (alpha/2)) (rf : real f)
  (gf : aer_fit_metric (t+2) (grad f) Y alpha)
  (old : minimal (ob 0 (rad 128%N)) (vec f))
  (main : @aer_fit_projected_data R m l data Z (grad f) Y (cuts 112%N) amp A)
  (lower : inner <= mag (mul (cuts 96%N) u 0))
  (ru : star u = u) (rh : real U).


(** Source for [aer_fit_cell_solution_step]: blueprint eq:ce:moment.
    A minimal periodic representative suffices on the
    larger ball. The nonlinear correction is minimal on
    the plateau of the final multiplier. *)
Theorem aer_fit_cell_solution_step :
  exists c mass e, [ /\ system (top+2) c (update.1*amp), real c,
    minimal (ob 0 (rad 88%N)) (vec (plus f c)),
    (forall r, W low (mul z (sub (U r) (mul (c r) u))) (update.2*amp^+2)) &
    [ /\ W top mass sizes.1.1, W top e reciprocal,
      W low (mul z (sub u mass)) (B*sizes.1.2*amp) &
      mul z (mul mass e) = z ] ].
Proof.
have [_ _ _ _ [_ cap]] := @aer_fit_orders m J0 order.
have bound : top <= d0%:Z by apply: le_trans _ cap; rewrite lerD2l.
have high : 3 <= top.
  have le : 3 <= t by rewrite lez_nat; apply: leq_trans _ order;
    exact (leq_trans (isT : (3 <= 4)%N) (leq_addl m 4)).
  apply: le_trans le _; by rewrite lerDl.
have band := aer_fit_band_square
  (@aer_fit_cutoff_square R m d0 rho cuts b B family 88%N isT).
have tp : 0 <= alpha := ltW (andP (aer_fit_slope_small small)).1.
have half : alpha/2 <= alpha by lra.
have f0 : system (top+2) f alpha
  by move=> i0; exact (aer_fit_wiener_order (le_refl _) half (prior i0)).
have le : top <= t+2 by rewrite lerD2l.
have old0 : minimal (ob 0 (rad 89%N)) (vec f).
  apply: (@aer_fit_minimal_restrict R m l T p q frame _ _ _ _ old
    (@metric_open_ball_open R (X m) _ _))=> [x hx|x hx //].
  apply: lt_le_trans hx _; by rewrite ler_pM2r // ler_nat.
have eqn := @aer_fit_cell_equation R m l T p q frame top alpha f Y high f0 rf
  (aer_fit_metric_lower le gf) d0 _ _ _ _ bound band old0.
have [c [Y0 [mass [e [cc rc gc cp [solved gain mc ec [gap inv]]]]]]] :=
  @aer_fit_local_improvement R m l J0 B A inner eps alpha limit rho cuts b Y f data amp
    order rp scale ap small family range tiny room prior rf gf eqn main lower ru rh.
have real0 : real (plus f c)
  by move=> k; rewrite aer_fit_star_add (rf k) (rc k).
exists c,mass,e; split.
- exact cc.
- exact rc.
2: exact gain.
2: by split.
exact (@aer_fit_cell_solution R m l T p q frame top alpha _ Y0 high cp real0 gc
  d0 _ _ _ _ bound band solved).
Qed.
End FitCellSolution.
