(** OpenAI (2026), Lemma 7.1. The data retained after one fitting step *)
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
From Federer Require Import ComplexScalarCoordinateBounds ComplexModulus.
From Federer Require Import NormDifferentialUP NormClassOneUP NormRegularity.
From OpenAI2026aer Require Import DescentScale InitialCylinder FitFamily GluedMinimal GluedJet
  GluedInitial FitPatchData FitRowEstimate FitCylinderMass FitSetup FitLocalImprovement
  FitHeightStep FitMassPrice FitMassAllowance FitThreshold FitConstants FitIncrementBounds
  FitIteration FitVector FitCellAdvance FitStepPrior FitStepResidual FitStepSize FitStepReport
  FitStoredPatch FitCellDomains FitUpdatedHeight FitPatchOrder FitCellMinimal.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitStepStore.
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
Local Notation fn := (E m -> E l).
Variables (Q j J : nat).
Variable frame : mk2_8_2_projections T p q.
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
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
Local Notation k0 := ((m+2)+(m+2)).+1.
Variables (C M r s : R).
Local Notation start := (@aer_glued_cylinder R m l U V a Q p q M r).
Local Notation cyl := (@aer_cylinder R m l a p q r).
Local Notation radius := (aer_scale_radius 2 s).
Local Notation allowance := (@aer_fit_mass_allowance R M s phase).
Local Notation mass := (@aer_fit_patch_mass R m l p q a U V Q r).
Local Notation data := (@aer_fit_patch_data R m l T p q a U V Q frame r s).
Local Notation ok := (@aer_fit_increment_bounds R m l (top+2) box K inc M s D J).
Local Notation b0 := (fun e => M*(e/s)^+j.-1).
Local Notation system := (@aer_fit_system R m [the finType of 'I_l]).
Local Notation vec := (@aer_fit_vector R m l).
Variables (d : nat) (y : E m).
Local Notation ell := (radius d).
Local Notation t := (D*ell).
Local Notation b := (b0 ell).
Local Notation amp := (beta*b).
Local Notation scale := ((t^+m)^-1).
Hypotheses (mp : 0 < M) (tol : aer_fit_setup_limits Z C M)
  (jk : (3 <= J)%N) (var : allard_local_varifold V)
  (rs : r = 512*s) (initial : start).
Local Notation output := (@aer_fit_step_output R m l p q a U V Q j Z M r s ell y).
Local Notation corrected := (fun (f : fn) (P : graph) x =>
  f x+t *: (vec P (t^-1 *: (x-y)) : E l)).
Local Notation before := (fun f : fn => forall x, measure_support mu x -> cyl x ->
  N m (horizontal x-y) <= 120*ell -> N l (vertical x-f (horizontal x)) <= amp*t).
Local Notation valid := (@aer_fit_stored_patch R m l T p q a U V Q j J frame Z C M r s).
Hypotheses (sp : 0 < s) (ys : N m y <= s) (high : (J <= j.-1)%N).
Variables (f : fn) (P : graph).
Local Notation g := (corrected f P).
Hypotheses (prior : ok d y f) (height1 : before f)
  (mass0 : mass ell y (allowance ell))
  (next : mass (ell/2) y (allowance (ell/2)))
  (point : exists x, [ /\ measure_support mu x, cyl x & N m (horizontal x-y) < ell ])
  (pc : system (top+2) P (inc*b)) (solved : minimal (ob y (88*ell)) g)
  (out : output g).


(** Source for [aer_fit_step_store]: blueprint ce:fit.
    The corrected graph is minimal on a larger ball
    than the one required in the induction. The
    original scale bounds for its jet come from the
    sum of all the increments. *)
Theorem aer_fit_step_store : valid d y g.
Proof.
have [large dp _ sn _] := aer_fit_setup_bounds Z.
have [ep es] := andP (@aer_fit_radius R s sp d).
have [_ _ _ [_ jp]] := @aer_fit_cell_indices R m l Q j Z.
have tp : 0 <= top+2 by rewrite !addr_ge0.
have idx : J.+2%:Z <= top+2.
  have under : (J <= j)%N := leq_trans high (leq_pred j).
  rewrite -addn2 PoszD lerD2r.
  apply: le_trans (_ : J%:Z <= T0) _; first by rewrite lez_nat.
  by rewrite lerDl.
have [new now jet0] := @aer_fit_cell_advance R m l (top+2) box K inc M s D J j.-1
  tp idx high jp sp large (normr_ge0 _) (ltW (aer_fit_setup_price Z)) (ltW mp)
  d y f P (aer_fit_setup_supply Z) prior pc.
have [centre pair0] := @aer_fit_step_report R m l T p q a U V Q j J frame Z C M r s
  ell y mp tol jk var rs initial ep es ys g jet0 out.
have old := (@aer_fit_setup_mass R m l Q j Z C M s ell (ltW mp) sp (ltW ep) tol).1.
have bm := @aer_fit_patch_mass_order R m l p q a U V Q r ell y ep _ _ old mass0.
have unit := ltW (andP (@aer_fit_relative_size R j M s ell mp ep es)).1.
have reg := @metric_open_ball_open R (X m) y (80*ell).
have step : data ell M C j J k0 y g.
  split.
  - have price := ler_wpM2r (ltW sp)
      (ler_wpM2r (ltW mp) (aer_fit_tolerance_slope tol)).
    exact (@aer_fit_cell_jet R m l _ g J J s _ _ reg (leqnn _) sp price jet0).
  - apply: (@aer_fit_minimal_restrict R m l T p q frame _ _ _ g solved reg).
    + move=> x hx; apply: lt_le_trans hx _.
      by rewrite ler_pM2r // ler_nat.
    by move=> x hx.
  - move=> x sx cx hx.
    have near : N m (horizontal x-y) <= 120*ell.
      rewrite /metric_open_ball /mkset (metric_sym (y:X m)) inner_metric_distanceE in hx.
      apply: le_trans (ltW hx) _; by rewrite ler_pM2r // ler_nat.
    have ok0 : 2 <= top+2 by rewrite lerDr !addr_ge0.
    exact (@aer_fit_updated_height R m l (top+2) P D ell beta b inc C f y
      (horizontal x) (vertical x) ok0 dp ep unit (aer_fit_tolerance_height tol)
      pc (@height1 x sx cx near)).
  - exact bm.
  exact centre.
exact (@Build_aer_fit_stored_patch R m l T p q a U V Q j J frame Z C M r s d y g
  step new now jet0 next point pair0).
Qed.
End FitStepStore.
