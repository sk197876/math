(** OpenAI (2026), Lemma 7.1. Transfer of the corrected moments to the stored graph *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP HilbertFormCompactness.
From Federer Require Import TensorUP Hom Bilinear CoveringFamilyUP
  MetricSubsetBackground MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting ComparisonAdaptedProjections.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction
  MeasureIntegralUP SummableRealFunctionUP HausdorffMeasure.
From Federer Require Import ComplexScalarUP ComplexScalarSealed RealTrigonometryUP
  CircularTrigonometryUP CircularTrigonometrySealed.
From Federer Require Import ComplexScalarCoordinateBounds ComplexModulus.
From Federer Require Import NormDifferentialUP NormClassOneUP NormRegularity.
From OpenAI2026aer Require Import GluedJet GluedInitial FitPatchData FitOrders FitSetup
  FitLocalImprovement FitProjectedPair FitHeightStep FitThreshold FitConstants FitPairPatch
  FailureWindow FitCellGeometry FitStepResidual FitStepSize FitCellMoment.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitStepReport.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (a : X n) (U : set (X n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation horizontal := (fun z : X n => (p (z-a) : X m)).
Local Notation vertical := (fun z : X n => (q (z-a) : X l)).
Variables (Q j J : nat).
Variable frame : mk2_8_2_projections T p q.
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation orders := (@aer_fit_gain_order m j).
Local Notation d0 := (@aer_fit_cutoff_order m j).
Variable Z : @aer_fit_setup R m l Q j.
Local Notation D := (aer_fit_period_size Z).
Local Notation B := (aer_fit_band_price Z).
Local Notation K0 := (aer_fit_ring_bound Z).
Local Notation constant := (aer_fit_mass_floor Z).
Local Notation eps := (aer_fit_principal_limit Z).
Local Notation alpha := (aer_fit_slope_limit Z).
Local Notation inner := ((D^+m)^-1*(constant/2)).
Local Notation A := (@aer_fit_cell_price R m l Q K0).
Local Notation beta := (@aer_fit_height_factor R j).
Local Notation update := (@aer_fit_improvement_cost R m l j B A inner eps alpha).
Local Notation sizes := (@aer_fit_pair_cost R m l eps orders B B A).
Local Notation reciprocal := (2*(2*B/inner)).
Local Notation inc := ( `|update.1*beta|).
Local Notation slope := (2*D* l%:R*inc).
Local Notation gap := ( `|B*sizes.1.2*beta|).
Local Notation moment0 := ( `|2^+(m+2)*update.2*beta^+2|).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation pos := (fun z : L => pi (set_val z)).
Local Notation base := (fun x : L => horizontal (pos x)).
Local Notation vert := (fun x : L => vertical (pos x)).
Local Notation cuts := (aer_fit_band_family Z).
Local Notation bump := (aer_fit_outer_bump Z).
Local Notation c := (aer_fit_weight_square Z).
Local Notation k0 := ((m+2)+(m+2)).+1.
Variables (C M r s : R).
Local Notation start := (@aer_glued_cylinder R m l U V a Q p q M r).
Local Notation core := [set x : L | N l (vert x) <= r].
Local Notation pair := (@aer_fit_pair_patch R L m V l base vert core D c
  (cuts 88%N) A sizes.1.1 reciprocal).
Local Notation b0 := (fun e => M*(e/s)^+j.-1).
Variables (ell : R) (y : E m).
Local Notation b := (b0 ell).
Hypotheses (mp : 0 < M) (tol : aer_fit_setup_limits Z C M)
  (jk : (3 <= J)%N) (var : allard_local_varifold V)
  (rs : r = 512*s) (initial : start).
Local Notation output := (@aer_fit_step_output R m l p q a U V Q j Z M r s ell y).
Hypotheses (ep : 0 < ell) (es : ell <= s) (ys : N m y <= s).


(** Source for [aer_fit_step_report]: blueprint eq:ce:moment
    and eq:ce:overlap. The relative error is quadratic
    both for the tests in the original coordinates and
    for the estimate used in the overlap argument. *)
Theorem aer_fit_step_report g :
  jet setT g J s (slope*M*s) -> output g ->
  @aer_fit_patch_centre R m l p q a U V r ell y g k0 (C*b^+2) /\
  pair (gap*b) (moment0*b^+2) y ell g.
Proof.
move=> [smooth _] [mass0 [u [a0 [e0 [R0 [total uc src ac [ec inv low moment gain]]]]]]].
have [large _ _ _ _] := aer_fit_setup_bounds Z.
have up := ltW (andP (@aer_fit_relative_size R j M s ell mp ep es)).1.
have [dw gu md mw off] := @aer_fit_cell_domain R m l T p q frame a U V Q M r s ell y
  ep es rs ys var initial.
have cd := @aer_failure_carrier_compact R m l T p q frame (p a+y) (q a) (120*ell) r.
have cf := norm_class_lower (leq_trans (isT : (1 <= 3)%N) jk) smooth.
have [zc _] := @aer_fit_step_band R m l Q j Z.
exact (@aer_fit_cell_moment R m l p q a U V r ell y D c d0 cuts bump B g R0 u a0 e0
  mass0 A sizes.1.1 reciprocal (B*sizes.1.2) update.2 beta b C ep large
  (aer_fit_setup_room Z) (aer_fit_setup_family Z) up (aer_fit_tolerance_test tol)
  dw md mw off var cd gu total cf zc uc src ac ec inv low moment gain).
Qed.
End FitStepReport.
