(** OpenAI (2026), Lemma 7.1. Consequences of the bounds on one stored graph *)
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
From OpenAI2026aer Require Import DescentScale InitialCylinder FitFamily GluedMinimal GluedJet
  FitSetup FitLocalImprovement FitHeightStep FitThreshold FitConstants FitStoredPatch
  FitPriorLipschitz FitStepSize FitCellDomains FitCellMinimal.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitStoredBounds.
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
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation horizontal := (fun z : X n => (p (z-a) : X m)).
Local Notation vertical := (fun z : X n => (q (z-a) : X l)).
Variables (Q j J : nat).
Variable frame : mk2_8_2_projections T p q.
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation ob := (@metric_open_ball R (X m)).
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).
Local Notation coeff := ({ffun 'I_m -> int} -> ComplexScalars.C R).
Local Notation graph := ('I_l -> coeff).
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
Local Notation inc := ( `|update.1*beta|).
Local Notation slope := (2*D* l%:R*inc).
Local Notation height := (D*(beta+ l%:R*inc)).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation pos := (fun z : L => pi (set_val z)).
Variables (C M r s : R).
Local Notation cyl := (@aer_cylinder R m l a p q r).
Local Notation radius := (aer_scale_radius 2 s).
Local Notation valid := (@aer_fit_stored_patch R m l T p q a U V Q j J frame Z C M r s).
Local Notation patch := (ob 0 (s/4)).
Local Notation cell d x := (patch `&` [set z | N m (z-x) < radius d/16]).
Hypotheses (mp : 0 < M) (sp : 0 < s) (cp : 0 < C)
  (tol : aer_fit_setup_limits Z C M) (jk : (3 <= J)%N).


(** Source for [aer_fit_stored_slope]: blueprint eq:ce:overlap.
    The estimate for the slope is at the original
    scale, even for a graph produced many steps later. *)
Lemma aer_fit_stored_slope d x f :
  valid d x f -> forall u v, N l (f u-f v) <= slope*M*N m (u-v).
Proof.
move=> good.
have [_ _ _ pos _] := aer_fit_setup_bounds Z.
have [F [_ _ lip]] := @aer_fit_prior_lipschitz R m l f J (slope*M) s jk
  (mulr_ge0 pos (ltW mp)) sp (aer_fit_stored_jet good).
exact (fun u v => (lip u v).1).
Qed.

(** Source for [aer_fit_stored_distance]: blueprint eq:ce:overlap.
    At a common support point the displacement is
    bounded by the initial relative height times the
    fitting radius. *)
Lemma aer_fit_stored_distance d x f :
  valid d x f -> forall z, measure_support mu z -> cyl z ->
  N m (horizontal z-x) <= 2*radius d ->
  N l (vertical z-f (horizontal z)) <= C*M*radius d.
Proof.
move=> good z sz cz near.
have [ep es] := andP (@aer_fit_radius R s sp d).
have [_ _ bound _ _] := aer_fit_stored_data good.
have inside : ob x (76*radius d) (horizontal z).
  rewrite /metric_open_ball /mkset (metric_sym (x:X m)) inner_metric_distanceE.
  apply: le_lt_trans near _; by rewrite ltr_pM2r // ltr_nat.
have um := (andP (@aer_fit_relative_size R j M s (radius d) mp ep es)).2.
exact (le_trans (bound z sz cz inside) (ler_wpM2r (ltW ep) (ler_wpM2l (ltW cp) um))).
Qed.

(** Source for [aer_fit_stored_minimal]: blueprint ce:fit.
    Only the smaller part that enters the partition
    of unity is needed for the eventual comparison. *)
Lemma aer_fit_stored_minimal d x f : valid d x f -> minimal (cell d x) f.
Proof.
move=> good.
have [_ mini _ _ _] := aer_fit_stored_data good.
have ep := (andP (@aer_fit_radius R s sp d)).1.
have sub : cell d x `<=` ob x (80*radius d).
  move=> z [_ near].
  rewrite /metric_open_ball /mkset (metric_sym (x:X m)) inner_metric_distanceE.
  apply: lt_le_trans near _.
  have one : radius d/16 <= radius d.
    by rewrite ler_pdivrMr // -{1}(mulr1 (radius d)) ler_pM2l // ler1n.
  apply: le_trans one _; by rewrite -[leLHS]mul1r ler_pM2r // ler1n.
have oa := @metric_open_ball_open R (X m) 0 (s/4).
have open0 := @aer_fit_cell_region R m patch x (radius d/16) oa.
exact (@aer_fit_minimal_restrict R m l T p q frame _ _ _ f mini open0 sub
  (fun _ _ => erefl)).
Qed.

(** Source for [aer_fit_stored_initial]: blueprint ce:fit.
    The first graph has a bounded jet on the whole
    domain of the limiting graph. *)
Lemma aer_fit_stored_initial k x f :
  (k <= J)%N -> valid 0%N x f -> jet patch f k s (C*M*s).
Proof.
move=> high good.
have oa := @metric_open_ball_open R (X m) 0 (s/4).
have le := ler_wpM2r (ltW sp) (ler_wpM2r (ltW mp) (aer_fit_tolerance_slope tol)).
exact (@aer_fit_cell_jet R m l patch f J k s _ _ oa high sp le (aer_fit_stored_jet good)).
Qed.
End FitStoredBounds.
