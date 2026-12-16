(** OpenAI (2026), Lemma 7.1. Construction at one radius from the preceding graph *)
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
From Allard Require Import AllardLocalFirstVariation.
From Federer Require Import NormDifferentialUP NormClassOneUP NormRegularity.
From OpenAI2026aer Require Import DescentScale InitialCylinder FitFamily GluedMinimal
  GluedInitial FitPatchData FitRowEstimate FitCylinderMass FitSetup FitLocalImprovement
  FitHeightStep FitMassPrice FitMassAllowance FitConstants FitIncrementBounds FitVector
  FitStepPrior FitStoredPatch FitStepStore FitStepAnalysis.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitStep.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (a : X n) (U : set (X n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation horizontal := (fun z : X n => (p (z-a) : X m)).
Local Notation vertical := (fun z : X n => (q (z-a) : X l)).
Local Notation fn := (E m -> E l).
Variables (Q j J : nat).
Variable frame : mk2_8_2_projections T p q.
Local Notation ob := (@metric_open_ball R (X m)).
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).
Local Notation coeff := ({ffun 'I_m -> int} -> ComplexScalars.C R).
Local Notation graph := ('I_l -> coeff).
Local Notation cap := (@aer_fit_mass_budget R m Q).
Variable Z : @aer_fit_setup R m l Q j.
Local Notation box := (aer_fit_box_size Z).
Local Notation D := (aer_fit_period_size Z).
Local Notation K := (aer_fit_scale_price Z).
Local Notation B := (aer_fit_band_price Z).
Local Notation K0 := (aer_fit_ring_bound Z).
Local Notation constant := (aer_fit_mass_floor Z).
Local Notation eps := (aer_fit_principal_limit Z).
Local Notation alpha := (aer_fit_slope_limit Z).
Local Notation inner := ((D^+m)^-1*(constant/2)).
Local Notation energy := (@aer_fit_energy_price R l K0 (m%:R*(m%:R*1))).
Local Notation A := (@aer_fit_cell_price R m l Q K0).
Local Notation beta := (@aer_fit_height_factor R j).
Local Notation update := (@aer_fit_improvement_cost R m l j B A inner eps alpha).
Local Notation inc := ( `|update.1*beta|).
Local Notation slope := (2*D* l%:R*inc).
Local Notation phase := (@aer_fit_mass_price R m cap slope beta energy).
Local Notation T0 := (j%:Z).
Local Notation top := (T0+1).
Variables (C M r s : R).
Local Notation start := (@aer_glued_cylinder R m l U V a Q p q M r).
Local Notation cyl := (@aer_cylinder R m l a p q r).
Local Notation radius := (aer_scale_radius 2 s).
Local Notation allowance := (@aer_fit_mass_allowance R M s phase).
Local Notation mass := (@aer_fit_patch_mass R m l p q a U V Q r).
Local Notation ok := (@aer_fit_increment_bounds R m l (top+2) box K inc M s D J).
Local Notation b0 := (fun e => M*(e/s)^+j.-1).
Local Notation vec := (@aer_fit_vector R m l).
Variables (d : nat) (y : E m).
Local Notation ell := (radius d).
Local Notation t := (D*ell).
Local Notation b := (b0 ell).
Local Notation amp := (beta*b).
Local Notation stationary := (@allard_local_total_first_variation R n m U V U = 0%E).
Hypotheses (mp : 0 < M) (tol : aer_fit_setup_limits Z C M)
  (jk : (3 <= J)%N) (qp : (0 < Q)%N)
  (ou : open U) (var : allard_local_varifold V) (stat : stationary)
  (rs : r = 512*s) (initial : start).
Local Notation corrected := (fun (f : fn) (P : graph) x =>
  f x+t *: (vec P (t^-1 *: (x-y)) : E l)).
Local Notation before := (fun f : fn => forall x, measure_support mu x -> cyl x ->
  N m (horizontal x-y) <= 120*ell -> N l (vertical x-f (horizontal x)) <= amp*t).
Local Notation valid := (@aer_fit_stored_patch R m l T p q a U V Q j J frame Z C M r s).
Hypotheses (sp : 0 < s) (ys : N m y <= s) (high : (J <= j.-1)%N).


(** Source for [aer_fit_step]: blueprint ce:fit.
    No uniqueness of the periodic representative or of
    the fitted graph is required. The stored quantities
    permit the induction to continue and suffice for
    comparing any two choices. *)
Theorem aer_fit_step f :
  ok d y f -> minimal (ob y (128*ell)) f ->
  before f -> mass ell y (allowance ell) ->
  exists g, valid d y g.
Proof.
move=> prior old height1 mass0.
have [ep es] := andP (@aer_fit_radius R s sp d).
have [jet0 [F [Y [repr fc rf old0 [gf [fc0 gf0]]]]]] :=
  @aer_fit_step_prior R m l T p q Q j J frame Z C M s d y f
    (ltW mp) sp tol prior old.
have [next point [P [pc solved out]]] :=
  @aer_fit_step_analysis R m l T p q a U V Q j J frame Z C M r s ell y
    mp tol jk qp ou var stat rs initial ep es ys f F Y jet0 repr fc rf old0 gf
    fc0 gf0 height1 mass0.
exists (corrected f P).
exact (@aer_fit_step_store R m l T p q a U V Q j J frame Z C M r s d y
  mp tol jk var rs initial sp ys high f P prior height1 mass0 next point pc solved out).
Qed.
End FitStep.
