(** OpenAI (2026), Lemma 7.1. Starting the iteration and passing to the smaller radius *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MetricClosedBalls GrassmannAbbreviations EuclideanInnerProduct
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
From Allard Require Import AllardLocalFirstVariation.
From OpenAI2026aer Require Import DescentScale FitFamily FitAcceptance GluedMinimal
  GluedInitial FitPatchData FitSetup FitLocalImprovement FitHeightStep FitMassAllowance
  FitConstants FitIncrementBounds FitStep FitCellDomains FitCellMinimal FitStoredPatch.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitStoredInduction.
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
Variables (Q j J : nat).
Variable frame : mk2_8_2_projections T p q.
Local Notation ob := (@metric_open_ball R (X m)).
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).
Local Notation coeff := ({ffun 'I_m -> int} -> ComplexScalars.C R).
Local Notation graph := ('I_l -> coeff).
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
Local Notation A := (@aer_fit_cell_price R m l Q K0).
Local Notation beta := (@aer_fit_height_factor R j).
Local Notation update := (@aer_fit_improvement_cost R m l j B A inner eps alpha).
Local Notation inc := ( `|update.1*beta|).
Local Notation window := (2*K*inc).
Local Notation height := (D*(beta+ l%:R*inc)).
Local Notation T0 := (j%:Z).
Local Notation top := (T0+1).
Variables (C M r s : R).
Local Notation start := (@aer_glued_cylinder R m l U V a Q p q M r).
Local Notation radius := (aer_scale_radius 2 s).
Local Notation mass := (@aer_fit_patch_mass R m l p q a U V Q r).
Local Notation stationary := (@allard_local_total_first_variation R n m U V U = 0%E).
Hypotheses (mp : 0 < M) (tol : aer_fit_setup_limits Z C M)
  (jk : (3 <= J)%N) (qp : (0 < Q)%N)
  (ou : open U) (var : allard_local_varifold V) (stat : stationary)
  (rs : r = 512*s) (initial : start).
Local Notation valid := (@aer_fit_stored_patch R m l T p q a U V Q j J frame Z C M r s).
Local Notation accept := (@aer_fit_accept R m l p q a U V r s (M/s^+j.-1) j).
Hypotheses (sp : 0 < s) (high : (J <= j.-1)%N).


(** Source for [aer_fit_stored_start]: blueprint ce:fit.
    Only the initial mass comparison is needed in
    addition to the conical bound. The first
    correction is made to the zero graph. *)
Theorem aer_fit_stored_start y :
  N m y <= s -> mass s y M -> exists g, valid 0%N y g.
Proof.
move=> ys init.
have [large _ _ _ _] := aer_fit_setup_bounds Z.
have zero := @aer_fit_increment_zero R m l (top+2) box K inc M s D J y.
have prior := @aer_fit_flat_prior R m l T p q frame (ob y (128*radius 0%N))
  (@metric_open_ball_open R (X m) _ _).
apply: (@aer_fit_step R m l T p q a U V Q j J frame Z C M r s 0%N y
  mp tol jk qp ou var stat rs initial sp ys high (fun _ => 0) zero prior).
- move=> x sx cx _.
  rewrite /aer_scale_radius expr0 divr1.
  exact (@aer_fit_height_initial R m l p q a U V r s M j Q D mp sp large rs
    initial x sx cx).
by rewrite /aer_scale_radius expr0 divr1 aer_fit_mass_start.
Qed.

(** Source for [aer_fit_stored_next]: blueprint eq:ce:accept.
    Acceptance at the old radius gives the height
    bound on the new testing window. The projected
    mass comparison has already been transported. *)
Theorem aer_fit_stored_next d y f :
  N m y <= s -> valid d y f -> accept d y f -> exists g, valid d.+1 y g.
Proof.
move=> ys good yes.
have [large _ _ _ _] := aer_fit_setup_bounds Z.
have [ep _] := andP (@aer_fit_radius R s sp d).
have [_ old _ _ _] := aer_fit_stored_data good.
have jp := leq_trans (leq_trans (isT : (1 <= 4)%N) (leq_addl m 4)) (aer_fit_setup_order Z).
have prior : minimal (ob y (128*radius d.+1)) f.
  apply: (@aer_fit_minimal_restrict R m l T p q frame _ _ f f old
    (@metric_open_ball_open R (X m) _ _)).
  - move=> x hx; apply: lt_le_trans hx _.
    rewrite aer_scale_radius_step.
    have eqn : 128*(radius d/2) = 64*radius d.
      have val : (128:R) = 64*2 by ring.
      by rewrite val -mulrA [2*(_/2)]mulrCA mulfV // mulr1.
    by rewrite eqn ler_pM2r // ler_nat.
  by move=> x hx.
apply: (@aer_fit_step R m l T p q a U V Q j J frame Z C M r s d.+1 y
  mp tol jk qp ou var stat rs initial sp ys high f (aer_fit_stored_increments good) prior).
- exact (@aer_fit_height_next R m l p q a U V r s M j D mp sp large d y f jp yes).
by rewrite aer_scale_radius_step; exact (aer_fit_stored_mass good).
Qed.
End FitStoredInduction.
