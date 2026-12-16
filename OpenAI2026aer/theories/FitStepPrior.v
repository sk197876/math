(** OpenAI (2026), Lemma 7.1. The periodic representative of a previously accepted graph *)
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
From Federer Require Import TensorUP Hom EuclideanInnerProduct ComplexScalarUP
  ComplexScalarSealed RealTrigonometryUP CircularTrigonometryUP CircularTrigonometrySealed.
From OpenAI2026aer Require Import DescentScale FitFamily GluedMinimal GluedJet FitChoice
  FitOrders FitRowEstimate FitSetup FitLocalImprovement FitHeightStep FitThreshold
  FitConstants FitIncrementBounds FitWiener FitIteration FitRealIteration FitMetric FitVector
  FitGraphJets FitCellAddition FitCellAdvance FitSmallGraph.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitStepPrior.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (Q j J : nat).
Variable frame : mk2_8_2_projections T p q.
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation ob := (@metric_open_ball R (X m)).
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).
Local Notation orders := (@aer_fit_gain_order m j).
Local Notation d0 := (@aer_fit_cutoff_order m j).
Variable Z : @aer_fit_setup R m l Q j.
Local Notation box := (aer_fit_box_size Z).
Local Notation D := (aer_fit_period_size Z).
Local Notation rho := (D^-1).
Local Notation K := (aer_fit_scale_price Z).
Local Notation B := (aer_fit_band_price Z).
Local Notation K0 := (aer_fit_ring_bound Z).
Local Notation constant := (aer_fit_mass_floor Z).
Local Notation eps := (aer_fit_principal_limit Z).
Local Notation alpha := (aer_fit_slope_limit Z).
Local Notation limit := (aer_fit_step_limit Z).
Local Notation inner := ((D^+m)^-1*(constant/2)).
Local Notation A := (@aer_fit_cell_price R m l Q K0).
Local Notation beta := (@aer_fit_height_factor R j).
Local Notation update := (@aer_fit_improvement_cost R m l j B A inner eps alpha).
Local Notation inc := ( `|update.1*beta|).
Local Notation slope := (2*D* l%:R*inc).
Local Notation T0 := (j%:Z).
Local Notation top := (T0+1).
Variables (C M s : R).
Local Notation radius := (aer_scale_radius 2 s).
Local Notation ok := (@aer_fit_increment_bounds R m l (top+2) box K inc M s D J).
Local Notation q0 := ((m+2)%:Z).
Local Notation system := (@aer_fit_system R m [the finType of 'I_l]).
Local Notation real := (@aer_fit_real_system R m 'I_l).
Local Notation grad := (@aer_fit_slope R m l).
Local Notation metric := (@aer_fit_metric R m l).
Local Notation vec := (@aer_fit_vector R m l).


(** Source for [aer_fit_cell_indices]: blueprint ce:fit.
    Two derivatives above the order of the measured
    fields suffice for the energy and flux estimates. *)
Lemma aer_fit_cell_indices :
  [ /\ 3 <= top, q0+1+1 <= top, top <= d0%:Z &
    q0 <= top /\ (0 < j.-1)%N ].
Proof.
have order := aer_fit_setup_order Z.
have [bot _ _ _ [_ cap0]] := @aer_fit_orders m j order.
have pn : 0 <= q0 by [].
rewrite normrN (ger0_norm pn) in bot.
have lo : q0 <= T0 by apply: le_trans _ bot; rewrite lerDl.
have low : q0 <= top by apply: le_trans lo _; rewrite lerDl.
have four := leq_trans (leq_addl m 4) order.
have high : 3 <= T0 by rewrite lez_nat; exact (leq_trans (isT : (3 <= 4)%N) four).
split.
- apply: le_trans high _; by rewrite lerDl.
- rewrite lerD2r; apply: le_trans _ bot; by rewrite lerD2l.
- apply: le_trans _ cap0; by rewrite lerD2l.
split=> //.
rewrite ltn_predRL; exact (leq_trans (isT : (2 <= 4)%N) four).
Qed.

(** Source for [aer_fit_step_prior]: blueprint ce:fit.
    At the current radius choose one representative
    of the old graph on the period cube and invert
    its metric before solving the projected equations. *)
Theorem aer_fit_step_prior d y f :
  0 <= M -> 0 < s -> aer_fit_setup_limits Z C M ->
  ok d y f -> minimal (ob y (128*radius d)) f ->
  jet setT f J s (slope*M*s) /\
  exists F Y, [ /\ (forall z, N m z <= box ->
    f (y+D*radius d *: z) = f y+D*radius d *: (vec F z : E l)),
    system (top+2) F (alpha/2), real F,
    minimal (ob 0 (128*rho)) (vec F) &
    metric (T0+2) (grad F) Y alpha /\
    system (top+2) F 1 /\ metric top (grad F) Y 1 ].
Proof.
move=> mp sp tol prior old.
have [large dp _ _ _] := aer_fit_setup_bounds Z.
have kp := ltW (aer_fit_setup_price Z).
have [ctl0 jet0] := @aer_fit_cell_prior R m l (top+2) box K inc M s D J
  sp large (normr_ge0 _) kp mp d y f prior.
have ep := (andP (@aer_fit_radius R s sp d)).1.
have [F [fc rf repr]] := ctl0 _ (mulr_gt0 dp ep) (le_refl _).
have near := @aer_fit_cell_old R m l T p q frame F f y D (radius d) box
  dp ep repr 128 (ltW (aer_fit_setup_wide Z)) old.
have half : system (top+2) F (alpha/2).
  move=> i; exact (aer_fit_wiener_order (le_refl _) (aer_fit_tolerance_window tol) (fc i)).
have small := aer_fit_setup_parameters Z.
have lower : alpha/2 <= alpha.
  have ap := (andP (aer_fit_slope_small small)).1.
  by rewrite ler_pdivrMr // -{1}(mulr1 alpha) ler_pM2l // ler1n.
have full : system (top+2) F alpha.
  move=> i; exact (aer_fit_wiener_order (le_refl _) lower (half i)).
have tp : 0 <= T0 by [].
have [Y gc] := @aer_fit_small_metric R m l T0 orders B A inner eps limit alpha F tp small full.
have budget := @aer_fit_metric_budget R m l T0 orders B A inner eps limit alpha F small full Y gc.
split; first exact jet0.
exists F,Y; split.
- exact repr.
- exact half.
- exact rf.
- exact near.
exact (conj gc budget).
Qed.
End FitStepPrior.
