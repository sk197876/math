(** OpenAI (2026), Lemma 7.1. Regularity of the difference from the moment bounds *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitPairSystem.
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


(** Source for [aer_fit_pair_constant]: blueprint eq:ce:overlap.
    The constant is independent of the two radii. *)
Definition aer_fit_pair_constant := `|price|+1.

Variables (f g : field) (u a e : coeff) (U A0 h0 : R).
Hypotheses (fc : system (top+2) f alpha) (gc : system (top+2) g alpha)
  (rf : real f) (rg : real g)
  (mf : minimal (ob 0 (rad 60%N)) (vec f))
  (mg : minimal (ob 0 (rad 60%N)) (vec g))
  (uc : W (-q0) u U) (ac : W q0 a A0) (ec : W q0 e H)
  (inv : mul z (mul a e) = z)
  (low : W (-q0) (mul z (sub u a)) (X0*h0))
  (xp : 0 <= X0) (yp : 0 <= Y0) (hp : 0 <= h0 <= 1).

(** Source for [aer_fit_pair_system]: blueprint eq:ce:overlap.
    The two graph equations imply the homogeneous secant
    system. On two nested cutoffs the moment bounds then
    yield a regular representative of the difference. *)
Theorem aer_fit_pair_system :
  (forall k, (k < 60)%N -> forall j, W (-q0) (mul (cuts k) (mul (diff f g j) u))
    (Y0*h0^+2)) ->
  exists h, system (t+2) h (aer_fit_pair_constant*h0^+2) /\
    forall j, mul r (h j) = mul r (diff f g j).
Proof.
move=> moments.
have one := @aer_fit_pair_metric R m l T p q frame J0 rho cuts b B A inner eps limit
  alpha order rp family small.
have [F0 [fc0 fm af]] := one f fc rf mf.
have [G0 [gc0 gm ag]] := one g gc rg mg.
have pos := ltW (andP (aer_fit_slope_small small)).1.
have [h [hc same]] := @aer_fit_pair_interior R m l J0 f g F0 G0 alpha fc0 gc0
  fm gm rho cuts b B u a e U A0 H X0 Y0 h0 order rp family pos
  (aer_fit_secant_small small) uc ac ec inv low xp yp hp
  (moments 56%N isT) (moments 40%N isT)
  (fun j => conj (af 56%N isT j) (ag 56%N isT j))
  (fun j => conj (af 40%N isT j) (ag 40%N isT j)).
have le : price <= aer_fit_pair_constant
  by apply: le_trans (ler_norm _) _; rewrite lerDl.
exists h; split.
- move=> j; exact (aer_fit_wiener_order (le_refl _)
    (ler_wpM2r (sqr_ge0 h0) le) (hc j)).
by move=> j; exact (congr1 (fun w : field => w j) same).
Qed.
End FitPairSystem.
