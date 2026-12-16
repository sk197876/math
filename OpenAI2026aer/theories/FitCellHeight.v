(** OpenAI (2026), Lemma 7.1. Height and mass in coordinates of the old graph *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal constructive_ereal ereal topology ring lra.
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
From Federer Require Import EuclideanCoordinateMetric NormDifferentialLocal NormDifferentialDirectional
  NormDifferentialArithmetic NormDifferentialSubtraction NormDifferentialLinear.
From Federer Require Import MetricSubsetBackground MeasureUP MeasureBasic MeasureRestriction
  MeasureSupport EuclideanBallVolume.
From Allard Require Import AllardVarifolds AllardLocalVarifolds AllardCompactnessStatement.
From OpenAI2026aer Require Import GluedInitial FitGraphDisplacement FitCellScale
  FitCylinderMass FitPriorLipschitz.
From Federer Require Import InnerNormInequalities.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitCellHeight.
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


Variables (a : E n) (U : set (X n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation L0 := (@metric_subset R GB (pi @^-1` U)).
Local Notation pos := (fun z : L0 => pi (set_val z)).
Variable V : set L0 -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation horizontal := (fun z : X n => (p (z-a) : X m)).
Local Notation vertical := (fun z : X n => (q (z-a) : X l)).
Variables (Q : nat) (M r s ell : R) (y : E m) (D : set (X n)).
Local Notation start := (@aer_glued_cylinder R m l U V a Q p q M r).
Local Notation bundle := (measure_restrict V (pos @^-1` D)).
Local Notation support x := (measure_support mu x /\ D x).
Variables (f : E m -> E l) (k : nat) (C amp T0 : R).
Local Notation t := (T0*ell).
Hypotheses (ep : 0 < ell) (es : ell <= s) (rs : r = 512*s) (ys : N m y <= s)
  (k3 : (3 <= k)%N) (cn : 0 <= C) (small : C <= 1)
  (prior : jet setT f k s (C*s)) (dp : 0 < T0) (low : amp*t <= ell)
  (size : forall x, support x -> N m (horizontal x-y) <= 120*ell)
  (height : forall x, support x -> N l (vertical x-f (horizontal x)) <= amp*t).


(** Source for [aer_fit_cell_mass]: blueprint ce:fit.
    Before testing stationarity the old fit bounds the
    vertical diameter of the support. This gives a mass
    upper bound independent of the fitting radius. *)
Theorem aer_fit_cell_mass :
  allard_local_varifold V -> start ->
  exists mass, bundle setT = mass%:E /\
    0 <= mass <= @aer_fit_mass_budget R m Q*ell^+m.
Proof.
move=> var initial.
have sp := lt_le_trans ep es.
have py := @aer_glued_jet_value R (E m) (E l) (N m) (N l) (GN m) (GN l)
  setT f k s (C*s) y prior I.
have by0 : N l (f y) <= s.
  apply: le_trans py _; by rewrite -[leRHS]mul1r ler_pM2r.
have [F [_ _ lip]] := @aer_fit_prior_lipschitz R m l f k C s k3 cn sp prior.
apply: (@aer_fit_cylinder_mass R m l T p q a U V frame Q M r s ell y (f y) D
  ep es rs ys by0 var initial)=> x sx dx.
have bx := @size x (conj sx dx).
have vx := le_trans (@height x (conj sx dx)) low.
have fx := (lip (horizontal x) y).1.
have cap : C*N m (horizontal x-y) <= 120*ell.
  apply: le_trans (ler_wpM2r (inner_norm_nonnegative (IP m) _) small) _.
  by rewrite mul1r.
have add := inner_norm_triangle (IP l) (vertical x-f (horizontal x))
  (f (horizontal x)-f y).
rewrite addrA subrK in add.
split=> //; apply: le_trans add _; apply: le_trans (lerD vx (le_trans fx cap)) _.
by rewrite addrC -[ell in _+ell]mul1r -mulrDl natr1.
Qed.

Variables (g : E m -> E l) (rho : R).
Local Notation h x := (t^-1 *: (horizontal x-y)).
Local Notation delta := (@aer_fit_displacement R n m p a y t l q (f y) g).
Hypotheses (room : 128*T0^-1 < rho)
  (repr : forall z, N m z <= rho -> f (y+t *: z) = f y+t *: g z).

(** Source for [aer_fit_cell_inside]: blueprint ce:fit.
    The whole carrier lies inside the coordinate ball. *)
Lemma aer_fit_cell_inside x : support x -> N m (h x) < rho.
Proof.
move=> sx.
have le : N m (h x) <= 120*T0^-1
  by rewrite (@aer_fit_cell_radius R m T0 ell y dp ep); exact (@size x sx).
apply: le_lt_trans le _; apply: le_lt_trans _ room.
by rewrite ler_pM2r ?invr_gt0 // ler_nat.
Qed.

(** Source for [aer_fit_cell_displacement]: blueprint eq:ce:moment.
    The constant vertical translation cancels in the
    displacement. *)
Lemma aer_fit_cell_displacement x :
  support x -> delta x = t^-1 *: (vertical x-f (horizontal x)).
Proof.
move=> sx.
have tp := mulr_gt0 dp ep.
have eqn := @repr (h x) (ltW (@aer_fit_cell_inside x sx)).
rewrite (@aer_fit_cell_position R m T0 ell y dp ep (horizontal x)).1 in eqn.
rewrite eqn opprD addrA scalerDr scalerN scalerA mulVf ?(gt_eqF tp) // scale1r.
by [].
Qed.

(** Source for [aer_fit_cell_height]: blueprint eq:ce:moment.
    The weighted gap estimate uses the height in units
    of the period coordinate. *)
Lemma aer_fit_cell_height x :
  support x -> N l (delta x) <= amp.
Proof.
move=> sx; rewrite (@aer_fit_cell_displacement x sx).
have tp := mulr_gt0 dp ep.
have ip : 0 <= t^-1 by rewrite invr_ge0 ltW.
by rewrite inner_normZ (ger0_norm ip) mulrC ler_pdivrMr //; exact (@height x sx).
Qed.
End FitCellHeight.
