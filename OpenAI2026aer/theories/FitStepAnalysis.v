(** OpenAI (2026), Lemma 7.1. Application of stationarity in a single fitting cell *)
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
From OpenAI2026aer Require Import InitialCylinder GluedMinimal GluedJet GluedInitial
  FitPatchData FitOrders FitRowEstimate FitCylinderMass FitSetup FitLocalImprovement
  FitHeightStep FitMassPrice FitMassAllowance FitThreshold FitConstants FitIteration
  FitRealIteration FitMetric FitVector FitGraphJets FailureWindow FitCellGeometry FitStepPrior
  FitStepResidual FitStepSize FitCellTransport FitStepCorrection.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitStepAnalysis.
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
Local Notation d0 := (@aer_fit_cutoff_order m j).
Local Notation cap := (@aer_fit_mass_budget R m Q).
Variable Z : @aer_fit_setup R m l Q j.
Local Notation box := (aer_fit_box_size Z).
Local Notation D := (aer_fit_period_size Z).
Local Notation rho := (D^-1).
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
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation pos := (fun z : L => pi (set_val z)).
Local Notation cuts := (aer_fit_band_family Z).
Local Notation bump := (aer_fit_outer_bump Z).
Local Notation chi := (aer_fit_root_weight Z).
Local Notation c := (aer_fit_weight_square Z).
Local Notation dc := (aer_fit_weight_gradient Z).
Local Notation T0 := (j%:Z).
Local Notation top := (T0+1).
Variables (C M r s : R).
Local Notation start := (@aer_glued_cylinder R m l U V a Q p q M r).
Local Notation cyl := (@aer_cylinder R m l a p q r).
Local Notation allowance := (@aer_fit_mass_allowance R M s phase).
Local Notation mass := (@aer_fit_patch_mass R m l p q a U V Q r).
Local Notation b0 := (fun e => M*(e/s)^+j.-1).
Local Notation matrix := ('I_m -> 'I_m -> coeff).
Local Notation system := (@aer_fit_system R m [the finType of 'I_l]).
Local Notation real := (@aer_fit_real_system R m 'I_l).
Local Notation grad := (@aer_fit_slope R m l).
Local Notation metric := (@aer_fit_metric R m l).
Local Notation vec := (@aer_fit_vector R m l).
Variables (ell : R) (y : E m).
Local Notation carrier := (@aer_failure_carrier R m l p q (p a+y) (q a) (120*ell) r).
Local Notation t := (D*ell).
Local Notation b := (b0 ell).
Local Notation amp := (beta*b).
Local Notation room := (128*rho < @CircularTrigonometry.half_period R).
Local Notation stationary := (@allard_local_total_first_variation R n m U V U = 0%E).
Hypotheses (mp : 0 < M) (tol : aer_fit_setup_limits Z C M)
  (jk : (3 <= J)%N) (qp : (0 < Q)%N)
  (ou : open U) (var : allard_local_varifold V) (stat : stationary)
  (rs : r = 512*s) (initial : start).
Local Notation output := (@aer_fit_step_output R m l p q a U V Q j Z M r s ell y).
Local Notation corrected := (fun (f : fn) (P : graph) x =>
  f x+t *: (vec P (t^-1 *: (x-y)) : E l)).
Local Notation before := (fun f : fn => forall x, measure_support mu x -> cyl x ->
  N m (horizontal x-y) <= 120*ell -> N l (vertical x-f (horizontal x)) <= amp*t).
Hypotheses (ep : 0 < ell) (es : ell <= s) (ys : N m y <= s).
Variables (f : fn) (F : graph) (Y : matrix).
Hypotheses (prior : jet setT f J s (slope*M*s))
  (repr : forall x, N m x <= box -> f (y+t *: x) = f y+t *: (vec F x : E l))
  (fc : system (top+2) F (alpha/2)) (rf : real F)
  (old0 : minimal (ob 0 (128*rho)) (vec F))
  (gf : metric (T0+2) (grad F) Y alpha)
  (fc0 : system (top+2) F 1) (gf0 : metric top (grad F) Y 1)
  (height1 : before f) (mass0 : mass ell y (allowance ell)).


(** Source for [aer_fit_step_analysis]: blueprint ce:fit.
    Transport the projected mass using the old fit.
    Use the measured horizontal and vertical fields
    in the same cylinder to correct the graph. *)
Theorem aer_fit_step_analysis :
  [ /\ mass (ell/2) y (allowance (ell/2)),
    (exists x, [ /\ measure_support mu x, cyl x & N m (horizontal x-y) < ell ]) &
    exists P, [ /\ system (top+2) P (inc*b),
      minimal (ob y (88*ell)) (corrected f P) & output (corrected f P) ] ].
Proof.
have [large dp rp sn _] := aer_fit_setup_bounds Z.
have [high high0 under [_ jp]] := @aer_fit_cell_indices R m l Q j Z.
have [ap low _ _ _] := @aer_fit_step_size R m l Q j Z C M s ell mp ep es tol.
have pack : room.
  apply: le_lt_trans _ (aer_fit_setup_room Z).
  have pos := mulr_gt0 (ltac:(by rewrite ltr0n) : (0:R) < 128) rp.
  by rewrite -[leLHS]mul1r ler_pM2r // ler1n.
have sp := lt_le_trans ep es.
have close := (@aer_fit_setup_mass R m l Q j Z C M s ell
  (ltW mp) sp (ltW ep) tol).2.
have [dw _ _ _ _] := @aer_fit_cell_domain R m l T p q frame a U V Q M r s ell y
  ep es rs ys var initial.
have in0 x (hx : measure_support mu x /\ carrier x) :
    N l (vertical x-f (horizontal x)) <= amp*t.
  have loc := @aer_fit_cell_location R m l p q a r ell D y ep dp x hx.2.
  exact (@height1 x hx.1 (dw x hx.2) loc.1).
have [next z0 [m0 [fields [total src first0 main lower]]]] :=
  @aer_fit_cell_transport R m l T p q frame top F Y high fc0 rf gf0 a U V Q M r s ell D y
    ep es rs ys dp large ou var stat initial K0 chi c dc d0 cuts bump B pack
    (aer_fit_setup_family Z) (aer_fit_setup_ring Z) high0 under (aer_fit_setup_dimension Z)
    f J j.-1 slope beta box jk (mulr_ge0 sn (ltW mp)) (aer_fit_tolerance_tangent tol)
    prior ap low (aer_fit_setup_wide Z) repr old0 in0 constant (aer_fit_floor_test Z)
    qp jp sn (ltW (@aer_fit_height_factor_positive R j)) (ltW mp)
    (aer_fit_setup_test Z) close mass0.
split.
- exact next.
- exact z0.
exact (@aer_fit_step_correction R m l T p q a U V Q j frame Z C M r s ell y f F Y
  fields m0 mp ep es tol var repr fc rf gf old0 total src first0 main lower).
Qed.
End FitStepAnalysis.
